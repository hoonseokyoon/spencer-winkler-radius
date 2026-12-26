/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineBuilder
public import SpencerWinkler.MachineOutput
public import SpencerWinkler.Consequences

@[expose] public section

/-! End-to-end uniform compilation. The existential program, finite
    alphabets, and running-time polynomial are chosen before the input.
    The size parameter is used exclusively in the bound. -/
namespace P004.Paper.Poly
open Machine Machine.Blocks

def rawFrame (x : W) : Frame := ⟨data x [],[],[],[]⟩

theorem P.stack {I : Type} {n : I → ℕ} {x y : I → W}
    (h : P n x y) (hx : Sized n x) :
    ∃ c : Block, ∃ t : I → ℕ, Bound n t ∧ ∀ i,
      let p := link c
      let s := p.step^[t i] (p.start,(rawFrame (x i)).stacks)
      p.op s.1 = .halt ∧ (s.2 p.io).reverse.map p.write = y i := by
  have g := h.rev hx
  obtain ⟨a,u,hu,ha⟩ := build g hx
  let c := init ;;ₛ a ;;ₛ strip
  have start := ((Bound.const 10).mul hx).add (Bound.const 4)
  have finish := ((Bound.const 10).mul (g.size hx)).add (Bound.const 3)
  refine ⟨c,_,start.add (hu.add finish),?_⟩
  intro i
  have run := (init_spec (x i)).seq
    ((ha i ⟨[],[],[],[]⟩).seq (strip_spec (y i).reverse))
  dsimp only
  unfold c rawFrame
  rw [link_run run]
  refine ⟨link_halt _,?_⟩
  change ((data (y i).reverse []).reverse.map fun x => x.getD false) = y i
  simp [data,List.map_reverse,Function.comp_def]

abbrev UnaryIndex := {L : ℕ // 1 ≤ L}

theorem P.unary {out : UnaryIndex → W}
    (h : P (fun i : UnaryIndex => i.val) (fun i => List.replicate i.val true) out) :
    ∃ (q s C d : ℕ) (m : TM q s), 0 < C ∧
      ∀ L : ℕ, ∀ hL : 1 ≤ L, Prints m L (C*(L+1)^d) (out ⟨L,hL⟩) := by
  have hx : Sized (fun i : UnaryIndex => i.val) (fun i => List.replicate i.val true) :=
    Bound.input.mono (fun _ => by simp)
  obtain ⟨c,t,ht,run⟩ := h.stack hx
  obtain ⟨q,s,m,mc⟩ := Program.compile (link c)
  have a := (Bound.input.add ht).add (Bound.const 2)
  obtain ⟨d,hd⟩ := (Bound.const 20).mul (a.mul a)
  refine ⟨q,s,2^d,d,m,by positivity,?_⟩
  intro L hL
  let i : UnaryIndex := ⟨L,hL⟩
  have input : (link c).input L = (rawFrame (List.replicate i.val true)).stacks := by
    funext r
    cases r <;> simp [Program.input,link,rawFrame,Frame.stacks,data,i]
  have got : (link c).outputs L (t i) (out i) := by
    unfold Program.outputs
    rw [input]
    exact run i
  have le : 20*(L+t i+2)^2 ≤ 2^d*(L+1)^d := by
    rw [sq, ← mul_pow]
    exact (hd i).trans (Nat.pow_le_pow_left (by change L+2 ≤ 2*(L+1); omega) d)
  have print := mc L (t i) _ hL got
  unfold Prints at print ⊢
  dsimp only at print ⊢
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le le
  rw [hj, Nat.add_comm (20*_) j, Function.iterate_add_apply, halt_persists print.1]
  exact print

/-- Applying the compiler to an algorithm for the frozen encoding leaves
    no extra complexity premise or alternative notion of computation. -/
theorem B_of_words {f : UnaryIndex → Certificate}
    (correct : ∀ i, Certifies i.val (f i) ∧ Short i.val (f i))
    (computes : P (fun i : UnaryIndex => i.val) (fun i => List.replicate i.val true)
      (fun i => bits (f i))) : B := by
  obtain ⟨q,s,C,d,m,hC,h⟩ := computes.unary
  refine ⟨q,s,C,d,m,hC,?_⟩
  intro L hL
  obtain ⟨a,b⟩ := correct ⟨L,hL⟩
  exact ⟨_,a,b,cert_value a,h L hL⟩

end P004.Paper.Poly
