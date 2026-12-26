/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.PolyOps
public import SpencerWinkler.BitAdd

@[expose] public section

/-! Signed arithmetic on differences of binary naturals, without a
    machine integer or an oracle for normalization. -/
namespace P004.Paper.Poly
variable {I : Type} {n : I → ℕ} {x : I → W}
variable {a b : I → ℤ} {p q : I → ℚ} {u v : I → ℕ}

def PI (n : I → ℕ) (x : I → W) (a : I → ℤ) :=
  ∃ f g : I → ℕ, BN n x f ∧ BN n x g ∧ ∀ i, a i = (f i:ℤ) - g i

theorem PI.nat (h : BN n x u) : PI n x (fun i => u i) :=
  ⟨_,_,h,BN.const 0,fun _ => by simp⟩

theorem PI.add (h : PI n x a) (k : PI n x b) (s : Sized n x) :
    PI n x (fun i => a i + b i) := by
  obtain ⟨f,g,hf,hg,e⟩ := h
  obtain ⟨l,m,hl,hm,d⟩ := k
  exact ⟨_,_,hf.add hl s,hg.add hm s,fun i => by dsimp only; rw [e,d];omega⟩

theorem PI.sub (h : PI n x a) (k : PI n x b) (s : Sized n x) :
    PI n x (fun i => a i - b i) := by
  obtain ⟨f,g,hf,hg,e⟩ := h
  obtain ⟨l,m,hl,hm,d⟩ := k
  exact ⟨_,_,hf.add hm s,hg.add hl s,fun i => by dsimp only; rw [e,d];omega⟩

theorem PI.mul (h : PI n x a) (k : PI n x b) (s : Sized n x) :
    PI n x (fun i => a i * b i) := by
  obtain ⟨f,g,hf,hg,e⟩ := h
  obtain ⟨l,m,hl,hm,d⟩ := k
  refine ⟨_,_,(hf.mul hl s).add (hg.mul hm s) s,
    (hf.mul hm s).add (hg.mul hl s) s,?_⟩
  intro i
  dsimp only; rw [e,d]
  push_cast
  ring

theorem PI.negative (h : PI n x a) (s : Sized n x) :
    PB n x (fun i => decide (a i < 0)) := by
  obtain ⟨f,g,hf,hg,e⟩ := h
  exact (hf.lt hg s).congr fun i => by simp [e]

theorem PI.magnitude (h : PI n x a) (s : Sized n x) :
    BN n x (fun i => (a i).natAbs) := by
  obtain ⟨f,g,hf,hg,e⟩ := h
  exact ((BN.sub hf hg s).add (BN.sub hg hf s) s).same fun i => by
    have := e i
    omega

theorem PI.parts (h : PB n x (fun i => decide (a i < 0)))
    (k : BN n x (fun i => (a i).natAbs)) : PI n x a := by
  refine ⟨_,_,BN.cond h (BN.const 0) k,BN.cond h k (BN.const 0),?_⟩
  intro i
  simp only [decide_eq_true_eq]
  split <;> omega

theorem PQ.num (h : PQ n x p) : PI n x (fun i => (p i).num) :=
  PI.parts h.head h.tail.fst

theorem PQ.den (h : PQ n x p) : BN n x (fun i => (p i).den) := h.tail.snd
theorem PQ.build (h : PI n x (fun i => (p i).num)) (k : BN n x (fun i => (p i).den))
    (s : Sized n x) : PQ n x p :=
  (h.negative s).push ((h.magnitude s).pair k)
theorem PQ.nat (h : BN n x u) (s : Sized n x) : PQ n x (fun i => ↑(u i)) := by
  apply PQ.build _ _ s
  · simp only [Rat.num_natCast];exact PI.nat h
  · simp only [Rat.den_natCast];exact BN.const _

theorem PQ.inv (h : PQ n x p) (s : Sized n x) : PQ n x (fun i => (p i)⁻¹) := by
  have sg : PI n x (fun i => (p i).num.sign) := by
    have z := (h.num.magnitude s).zero_test
    have b := h.num.negative s
    refine PI.parts (b.congr ?_) ((BN.cond z (BN.const 0) (BN.const 1)).same ?_)
    · intro i; simp
    · intro i; simp [Int.natAbs_sign]
  apply PQ.build _ _ s
  · simp only [Rat.num_inv]; exact sg.mul (PI.nat h.den) s
  · have v := h.num.magnitude s
    exact (BN.cond v.zero_test (BN.const 1) v).same fun i => by simp [Rat.den_inv]

theorem UN.add (a : UN n x u) (b : UN n x v) : UN n x (fun i => u i + v i) :=
  (a.append b).congr fun _ => (List.replicate_add ..).symm

theorem UN.sub (a : UN n x u) (b : UN n x v) (s : Sized n x) :
    UN n x (fun i => u i - v i) :=
  (BN.sub (BN.of_unary a s) (BN.of_unary b s) s).to_unary
    ((a.bound s).mono fun _ => Nat.sub_le ..) s

theorem UN.mul (a : UN n x u) (b : UN n x v) (s : Sized n x) :
    UN n x (fun i => u i * v i) :=
  ((BN.of_unary a s).mul (BN.of_unary b s) s).to_unary ((a.bound s).mul (b.bound s)) s

end P004.Paper.Poly
