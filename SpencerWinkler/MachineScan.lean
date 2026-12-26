/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineCells

@[expose] public section

/-! A push writes one new first cell. A pop scans the interleaved bank
    to the first live cell of the requested owner and back to the blank
    at the left edge. The return sweep never changes a live letter. -/
namespace P004.Paper.Machine
open Tape

def Goes {U A : Type} (m : Code U A) (x : State U A) (t : ℕ) (y : State U A) :=
  ∃ k ≤ t, (Tape.step m)^[k] x = y

namespace Goes
variable {U A : Type} {m : Code U A} {x y z : State U A} {t u : ℕ}

theorem refl (m : Code U A) (x : State U A) : Goes m x 0 x := ⟨0,le_rfl,rfl⟩
theorem single (h : Tape.step m x = y) : Goes m x 1 y := ⟨1, le_rfl, h⟩
theorem mono (h : Goes m x t y) (le : t ≤ u) : Goes m x u y := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨k,hk.trans le,he⟩
theorem trans (h : Goes m x t y) (g : Goes m y u z) : Goes m x (t+u) z := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨j,hj,hf⟩ := g
  exact ⟨j+k, by omega, by rw [Function.iterate_add_apply,he,hf]⟩

end Goes

namespace Sim
variable {I X Q : Type}

abbrev M (I X Q : Type) := Code (Control Q X) (Aux I X)
abbrev S (I X Q : Type) := State (Control Q X) (Aux I X)

def home (q : Q) (r : Strip I X) : S I X Q := ⟨.ready q, [], none, r⟩
def returned (q : Q) (v : Option X) (r : Strip I X) : S I X Q :=
  ⟨.back q v, [], none, r⟩

variable [DecidableEq I] (p : Program I X Q)

def target (q : Q) := match p.op q with
  | .pop i _ => i
  | _ => p.io

def rules : M I X Q
  | .initial, a => some (.ready p.start, a, false)
  | .ready q, _ => match p.op q with
    | .push i x v => some (.ready v, some (.inr (.data i x)), false)
    | _ => some (.seek q, none, true)
  | .seek q, none => some (.back q none, none, false)
  | .seek q, some c => match select p (target p q) c with
    | none => some (.seek q, some c, true)
    | some x => some (.back q (some x), some (.inr .hole), false)
  | .back q v, some c => some (.back q v, some c, false)
  | .back q v, none => match p.op q with
    | .pop _ k => some (.ready (k v), some (.inr .hole), false)
    | _ => match v with
      | none => some (.emit, none, true)
      | some x => some (.ready q, some (.inr (.output (p.write x))), false)
  | .emit, some (.inr (.output b)) => some (.emit, some (.inl b), true)
  | .emit, _ => some (.rewind, none, false)
  | .rewind, some c => some (.rewind, some c, false)
  | .rewind, none => some (.done, none, true)
  | .done, _ => none

theorem boot (L : ℕ) (hL : 0 < L) :
    Tape.step (rules p) (initial .initial L) = home p.start (enc (raw L)) := by
  cases L with
  | zero => omega
  | succ L =>
    simp only [initial, ahead, List.replicate_succ, Tape.step, rules, behind,
      List.headD_cons, List.tail_cons, home, enc, raw, List.map_cons, List.map_replicate]
    rfl

theorem push (q v : Q) (i : I) (x : X) (h : p.op q = .push i x v) (r : Strip I X) :
    Tape.step (rules p) (home q r) = home v (some (.inr (.data i x)) :: r) := by
  simp [Tape.step, home, rules, h, behind]

theorem rev (q : Q) (v : Option X) (l : Cells I X) (r : Strip I X) :
    Goes (rules p) (behind (.back q v) (enc l ++ [none]) r) l.length
      (returned q v (enc l.reverse ++ r)) := by
  induction l generalizing r with
  | nil => exact Goes.refl _ _
  | cons a l ih =>
    have h : Tape.step (rules p) (behind (.back q v) (enc (a :: l) ++ [none]) r) =
        behind (.back q v) (enc l ++ [none]) (some a :: r) := by
      simp only [Tape.step, behind, enc, List.map_cons, List.cons_append, List.headD_cons,
        List.tail_cons, rules]
    have g := (Goes.single h).trans (ih (some a :: r))
    simpa [enc, Nat.add_comm] using g

theorem scan (q : Q) (l r : Cells I X) (z : Strip I X) (hz : z.headD none = none) :
    ∃ z' : Strip I X, z'.headD none = none ∧
      Goes (rules p) (ahead (.seek q) (enc l ++ [none]) (enc r ++ z))
        (l.length + 2*r.length + 1)
        (returned q (bank p r (target p q)).head?
          (enc l.reverse ++ enc (erase p (target p q) r) ++ z')) := by
  induction r generalizing l with
  | nil =>
    have h : Tape.step (rules p) (ahead (.seek q) (enc l ++ [none]) (enc [] ++ z)) =
        behind (.back q none) (enc l ++ [none]) (none :: z.tail) := by
      simp only [Tape.step, ahead, enc, List.map_nil, List.nil_append, hz, rules]
    refine ⟨none :: z.tail, rfl, ?_⟩
    simpa [enc, erase, Nat.add_comm] using (Goes.single h).trans (rev p q none l _)
  | cons a r ih =>
    cases sel : select p (target p q) a with
    | none =>
      have h : Tape.step (rules p) (ahead (.seek q) (enc l ++ [none]) (enc (a :: r) ++ z)) =
          ahead (.seek q) (enc (a :: l) ++ [none]) (enc r ++ z) := by
        simp only [Tape.step, ahead, enc, List.map_cons, List.cons_append, List.headD_cons,
          List.tail_cons, rules, sel]
      obtain ⟨z', hz', g⟩ := ih (a :: l)
      refine ⟨z',hz',?_⟩
      have h' : bank p (a :: r) (target p q) = bank p r (target p q) := by
        simp [bank,sel]
      have h'' : erase p (target p q) (a :: r) = a :: erase p (target p q) r := by
        rw [erase, sel]
      rw [h',h'']
      have e := (Goes.single h).trans g
      rw [show 1 + ((a::l).length + 2*r.length+1) =
        l.length + 2*(a::r).length + 1 by simp; omega] at e
      simpa [enc] using e
    | some x =>
      have h : Tape.step (rules p) (ahead (.seek q) (enc l ++ [none]) (enc (a :: r) ++ z)) =
          behind (.back q (some x)) (enc l ++ [none]) (some (.inr .hole) :: (enc r ++ z)) := by
        simp only [Tape.step, ahead, enc, List.map_cons, List.cons_append, List.headD_cons,
          List.tail_cons, rules, sel]
      refine ⟨z,hz,?_⟩
      have h' : bank p (a :: r) (target p q) = x :: bank p r (target p q) := by
        simp [bank,sel]
      rw [h',erase,sel]
      have e := ((Goes.single h).trans (rev p q (some x) l _)).mono
        (show 1+l.length ≤ l.length + 2*(a::r).length + 1 by omega)
      simpa [enc] using e

def clean (r : Cells I X) : Prop := ∀ b, .inr (.output b) ∉ r

theorem clean_erase (i : I) (r : Cells I X) (h : clean r) : clean (erase p i r) := by
  induction r with
  | nil => exact h
  | cons a r ih =>
    intro b
    have hc (b) := not_or.mp (mt List.mem_cons.mpr (h b))
    rw [erase]
    split
    · simp [(hc b).2]
    exact mt List.mem_cons.mp (not_or.mpr ⟨(hc b).1,ih (fun b => (hc b).2) b⟩)

theorem simulate_one (q : Q) (r : Cells I X) (z : Strip I X) (hz : z.headD none = none)
    (hc : clean r) :
    ∃ r' : Cells I X, ∃ z' : Strip I X, z'.headD none = none ∧ clean r' ∧
      r'.length ≤ r.length + 1 ∧
      bank p r' = (p.run q (bank p r)).2 ∧
      Goes (rules p) (home q (enc r ++ z)) (2*r.length + 3)
        (home (p.run q (bank p r)).1 (enc r' ++ z')) := by
  cases h : p.op q with
  | halt =>
    refine ⟨r,z,hz,hc,by omega,?_,?_⟩
    · simp [Program.run,h]
    · simp only [Program.run,h]
      exact (Goes.refl _ _).mono (Nat.zero_le _)
  | push i x v =>
    refine ⟨.inr (.data i x) :: r,z,hz,?_,le_rfl,?_,?_⟩
    · intro b; simp [hc b]
    · rw [bank_data]; simp [Program.run,h]
    · simp only [Program.run,h]
      exact (Goes.single (push p q v i x h _)).mono (by omega)
  | pop i k =>
    have start : Tape.step (rules p) (home q (enc r ++ z)) =
        ahead (.seek q) [none] (enc r ++ z) := by
      simp [Tape.step,home,rules,h]
    obtain ⟨z',hz',go⟩ := scan p q [] r z hz
    simp only [target,h,List.length_nil,zero_add,List.reverse_nil, show enc ([] : Cells I X) = []
      by rfl,List.nil_append] at go
    have done : Tape.step (rules p)
        (returned q (bank p r i).head? (enc (erase p i r) ++ z')) =
          home (k (bank p r i).head?) (some (.inr .hole) :: (enc (erase p i r) ++ z')) := by
      simp [Tape.step,returned,rules,h,home,behind]
    refine ⟨.inr .hole :: erase p i r, z', hz', ?_, ?_, ?_, ?_⟩
    · intro b; simp [clean_erase p _ _ hc b]
    · simp [erase_length]
    · rw [bank_hole,bank_erase]; simp [Program.run,h]
    · simp only [Program.run,h]
      exact (((Goes.single start).trans go).trans (Goes.single done)).mono (by omega)

def runtime (L t : ℕ) := t * (2 * (L+t)+3) + 1

theorem simulate (L t : ℕ) (hl : 0 < L) :
    let s := p.step^[t] (p.start, p.input L)
    ∃ r : Cells I X, ∃ z : Strip I X, z.headD none = none ∧ clean r ∧
      r.length ≤ L+t ∧ bank p r = s.2 ∧
      Goes (rules p) (initial .initial L) (runtime L t)
        (home s.1 (enc r ++ z)) := by
  induction t with
  | zero =>
    refine ⟨raw L, [], rfl, ?_, by simp [raw], bank_raw p L, ?_⟩
    · intro b
      simp [raw]
    · rw [List.append_nil]
      exact (Goes.single (boot p L hl)).mono (by simp [runtime])
  | succ t ih =>
    let s := p.step^[t] (p.start, p.input L)
    obtain ⟨r,z,hz,hc,hr,e,g⟩ := ih
    obtain ⟨u,v,hv,hu,lc,eq,go⟩ := simulate_one p s.1 r z hz hc
    rw [e] at eq go
    rw [Function.iterate_succ_apply']
    refine ⟨u,v,hv,hu,by omega,eq, (g.trans go).mono ?_⟩
    unfold runtime
    nlinarith

end Sim
end P004.Paper.Machine
