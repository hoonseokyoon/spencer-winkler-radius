/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineStack

@[expose] public section

/-! Relabel a typed finite control and finite work alphabet to the frozen
    machine model. This relabeling preserves every individual tape step.
    Input and output letters and the blank retain their literal meaning. -/
namespace P004.Paper.Machine
namespace Tape
noncomputable section

abbrev Letter (A : Type) := Option (Bool ⊕ A)

structure State (U A : Type) where
  pc : U
  left : List (Letter A)
  head : Letter A
  right : List (Letter A)

variable {U A : Type}

def ahead (q : U) (l r : List (Letter A)) : State U A :=
  ⟨q,l,r.headD none,r.tail⟩

def behind (q : U) (l r : List (Letter A)) : State U A :=
  ⟨q,l.tail,l.headD none,r⟩

abbrev Code (U A : Type) := U → Letter A → Option (U × Letter A × Bool)

def step (m : Code U A) (s : State U A) : State U A :=
  match m s.pc s.head with
  | none => s
  | some (v,x,true) => ahead v (x :: s.left) s.right
  | some (v,x,false) => behind v s.left (x :: s.right)

def initial (start : U) (L : ℕ) : State U A :=
  ahead start [] (List.replicate L (some (.inl true)))

def Done (m : Code U A) (u : State U A) (out : List Bool) : Prop :=
  m u.pc u.head = none ∧
  (u.head :: u.right).take out.length = out.map (fun b => some (.inl b)) ∧
  (u.head :: u.right).getD out.length none = none

section Encoding
variable [Fintype U] [Fintype A]

abbrev size (U : Type) [Fintype U] := Fintype.card U

def putLetter : Letter A → Sym (size A) :=
  Option.map (Sum.map id (Fintype.equivFin A))

def getLetter : Sym (size A) → Letter A :=
  Option.map (Sum.map id (Fintype.equivFin A).symm)

theorem read_put (x : Letter A) : getLetter (putLetter x) = x := by
  rcases x with _ | (x|x) <;> simp [putLetter, getLetter]

def putPC (start u : U) : Fin (size U + 1) := by
  classical
  exact if u = start then 0 else ((Fintype.equivFin U) u).succ

def getPC (start : U) : Fin (size U + 1) → U :=
  Fin.cases start (Fintype.equivFin U).symm

theorem get_put (start u : U) : getPC start (putPC start u) = u := by
  classical
  by_cases h : u = start <;> simp [getPC, putPC, h]

def code (start : U) (m : Code U A) : TM (size U) (size A) :=
  fun v x => (m (getPC start v) (getLetter x)).map
    (fun r => (putPC start r.1, putLetter r.2.1, r.2.2))

def embed (start : U) (s : State U A) : Config (size U) (size A) :=
  ⟨putPC start s.pc, s.left.map putLetter, putLetter s.head, s.right.map putLetter⟩

theorem put_head (l : List (Letter A)) :
    putLetter (l.headD none) = (l.map putLetter).headD none := by
  cases l <;> rfl

theorem embed_step (start : U) (m : Code U A) (s : State U A) :
    tick (code start m) (embed start s) = embed start (step m s) := by
  simp only [tick, code, embed, get_put, read_put, step]
  rcases h : m s.pc s.head with _ | ⟨q,x,b⟩
  · rfl
  cases b <;> simp only [ahead, behind, put_head, List.map_tail, List.map_cons, Option.map_some]

theorem embed_iter (start : U) (m : Code U A) (t : ℕ) (s : State U A) :
    (tick (code start m))^[t] (embed start s) =
      embed start ((step m)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, embed_step, Function.iterate_succ_apply']

theorem embed_input (start : U) (L : ℕ) :
    embed start (initial (A := A) start L) =
      let input : List (Sym (size A)) := List.replicate L (digit true)
      ⟨0,[],input.headD none,input.tail⟩ := by
  have pc : putPC start start = 0 := by simp [putPC]
  simp only [initial, ahead, embed, pc, put_head, List.map_nil, List.map_replicate,
    List.map_tail]
  rfl

theorem embed_done (start : U) {m : Code U A} {s : State U A} {out : List Bool}
    (h : Done m s out) :
    let u := embed start s
    code start m u.state u.head = none ∧
      (u.head :: u.right).take out.length = out.map digit ∧
      (u.head :: u.right).getD out.length none = none := by
  obtain ⟨stop,take,blank⟩ := h
  dsimp only [embed, code]
  rw [get_put, read_put, stop]
  refine ⟨rfl,?_,?_⟩
  · rw [← List.map_cons, ← List.map_take, take, List.map_map]
    rfl
  · rw [← List.map_cons]
    unfold List.getD at blank ⊢
    rw [List.getElem?_map]
    cases hx : (s.head :: s.right)[out.length]? <;> rw [hx] at blank
    · rfl
    · simp at blank
      rw [blank]
      rfl

theorem compiled (start : U) {m : Code U A} {L t n : ℕ} {out : List Bool}
    (ht : t ≤ n) (h : Done m ((step m)^[t] (initial start L)) out) :
    Prints (code start m) L n out := by
  have d := embed_done start h
  dsimp only at d
  rw [← embed_iter] at d
  unfold Prints
  dsimp only
  rw [← embed_input start L]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm t k, Function.iterate_add_apply, halt_persists d.1]
  exact d

end Encoding
end
end Tape
end P004.Paper.Machine
