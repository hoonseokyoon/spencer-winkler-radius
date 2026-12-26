/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.BitFold

@[expose] public section

/-! Unsigned binary arithmetic. The increment and decrement loops retain
the input prefix and its neighbor. The subtraction loop carries u+1-v,
with truncation in ℕ, so zero remembers strict underflow. -/
namespace P004.Paper.Poly
variable {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℕ}

theorem BN.bit0 (ha : BN n x a) : BN n x (fun i => 2*a i) :=
  ha.join (c:=fun _ => false) (P.const _)

theorem BN.bit1 (ha : BN n x a) : BN n x (fun i => 2*a i+1) :=
  ha.join (c:=fun _ => true) (P.const _)

theorem BN.zero_test (ha : BN n x a) : PB n x (fun i => decide (a i = 0)) := by
  refine ha.empty.congr ?_
  intro i
  apply congrArg (fun t => [t])
  exact Bool.eq_iff_iff.mpr (by simp only [List.isEmpty_iff_length_eq_zero,Nat.size_eq_bits_len,
    Nat.size_eq_zero,decide_eq_true_eq])

theorem BN.same (ha : BN n x a) (h : ∀ i, a i = b i) : BN n x b :=
  ha.congr fun i => congrArg Nat.bits (h i)

theorem Binary.size_succ (u : ℕ) : (u+1).size ≤ u.size+1 := by
  rw [Nat.size_le, pow_succ]
  have t := Nat.lt_size_self u
  omega

theorem BN.inc (ha : BN n x a) (hx : Sized n x) : BN n x (fun i => a i + 1) := by
  let F (_ : I) (u _ : ℕ) := packWord u.bits (u+1).bits
  have hd := ha.size_bound hx
  suffices h : P n x (fun i => F i (a i) 0) from P.snd h
  refine Binary.bitFold ha (BN.const 0) hx F (P.const _) (limit:=fun i => 3*(a i).size + 2)
    (((Bound.const 3).mul hd).add (Bound.const 2)) ?_ ?_
  · intro i u v hu _
    simp only [F,pack_length,Nat.size_eq_bits_len]
    have h1 := Nat.size_le_size hu
    have h2 := Binary.size_succ u
    omega
  intro J f w u v d e m _ _ h hd _
  have h₁ : BN m w u := P.fst h
  have h₂ : BN m w (fun j => u j+1) := P.snd h
  apply (h₁.join hd).pair
  refine (BN.cond hd h₂.bit0 h₁.bit1).same ?_
  intro j
  cases d j <;> simp
  omega

theorem BN.dec (ha : BN n x a) (hx : Sized n x) : BN n x (fun i => a i - 1) := by
  let F (_ : I) (u _ : ℕ) := packWord u.bits (u-1).bits
  have hd := ha.size_bound hx
  suffices h : P n x (fun i => F i (a i) 0) from P.snd h
  refine Binary.bitFold ha (BN.const 0) hx F (P.const _) (limit:=fun i => 3*(a i).size + 1)
    (((Bound.const 3).mul hd).add (Bound.const 1)) ?_ ?_
  · intro i u v hu _
    simp only [F,pack_length,Nat.size_eq_bits_len]
    have h1 := Nat.size_le_size hu
    have h2 := Nat.size_le_size (Nat.sub_le u 1)
    omega
  intro J f w u v d e m _ _ h hd _
  have h₁ : BN m w u := P.fst h
  have h₂ : BN m w (fun j => u j-1) := P.snd h
  apply (h₁.join hd).pair
  refine (BN.cond hd h₁.bit0 (BN.cond h₁.zero_test (BN.const 0) h₂.bit1)).same ?_
  intro j
  cases d j <;> simp
  split_ifs <;> omega

theorem Binary.size_add (u v : ℕ) : (u+v).size ≤ u.size+v.size+1 := by
  rw [Nat.size_le,pow_succ]
  have h1 := (Nat.lt_size_self u).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show u.size ≤ u.size+v.size by omega))
  have h2 := (Nat.lt_size_self v).trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show v.size ≤ u.size+v.size by omega))
  omega

theorem BN.add (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    BN n x (fun i => a i + b i) := by
  refine Binary.bitFold ha hb hx (fun _ u v => (u+v).bits) (P.const _)
    (((ha.size_bound hx).add (hb.size_bound hx)).add (Bound.const 1)) ?_ ?_
  · intro i u v hu hv
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size (Nat.add_le_add hu hv)).trans (Binary.size_add _ _)
  intro J f w u v d e m sw _ h hd he
  have h₁ : BN m w (fun j => u j + v j) := h
  have h₂ := h₁.join hd
  refine (BN.cond he (h₂.inc sw) h₂).same ?_
  intro j
  cases d j <;> cases e j <;> simp <;> omega

theorem BN.offsetSub (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    BN n x (fun i => a i + 1 - b i) := by
  refine Binary.bitFold ha hb hx (fun _ u v => (u+1-v).bits) (P.const _)
    ((ha.size_bound hx).add (Bound.const 1)) ?_ ?_
  · intro i u v hu hv
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size (show u+1-v ≤ a i+1 by omega)).trans (Binary.size_succ _)
  intro J f w u v d e m sw _ h hd he
  have h₁ : BN m w (fun j => u j + 1 - v j) := h
  have h₂ := (h₁.join hd).dec sw
  refine (BN.cond he (h₂.dec sw) h₂).same ?_
  intro j
  cases d j <;> cases e j <;> simp <;> omega

theorem BN.sub (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    BN n x (fun i => a i - b i) := by
  exact ((ha.offsetSub hb hx).dec hx).same (fun i => by omega)

theorem BN.le (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    PB n x (fun i => decide (a i ≤ b i)) := by
  exact (ha.sub hb hx).zero_test.congr (fun i => by simp [Nat.sub_eq_zero_iff_le])

theorem BN.lt (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    PB n x (fun i => decide (a i < b i)) := by
  exact (ha.offsetSub hb hx).zero_test.congr
    (fun i => by simp [Nat.sub_eq_zero_iff_le])

theorem BN.eq (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    PB n x (fun i => decide (a i = b i)) := by
  refine (P.ite (ha.le hb hx) (hb.le ha hx) (P.const [false])).congr ?_
  intro i
  by_cases le : a i ≤ b i
  · simp [le]; omega
  simp [le,show a i ≠ b i by omega]


theorem Binary.size_mul (u v : ℕ) : (u*v).size ≤ u.size+v.size := by
  rw [Nat.size_le,pow_add]
  have le := Nat.mul_le_mul_right v (Nat.lt_size_self u).le
  exact le.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self v) (by positivity))

theorem BN.mul (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    BN n x (fun i => a i * b i) := by
  refine Binary.bitFold ha (BN.const 0) hx (fun i u _ => (u*b i).bits)
    (P.nil.congr (by simp)) ((ha.size_bound hx).add (hb.size_bound hx)) ?_ ?_
  · intro i u v hu _
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size (Nat.mul_le_mul_right _ hu)).trans (Binary.size_mul _ _)
  intro J f w u v d e m sw inp h hd _
  have h₁ : BN m w (fun j => u j * b (f j)) := h
  have h₂ : BN m w (fun j => b (f j)) := inp.trans (P.sub f hb)
  refine (BN.cond hd (h₁.bit0.add h₂ sw) h₁.bit0).same ?_
  intro j
  cases d j <;> simp <;> ring

theorem BN.to_unary (ha : BN n x a) (hs : Bound n a) (hx : Sized n x) : UN n x a := by
  refine Binary.bitFold ha (BN.const 0) hx (fun _ u _ => List.replicate u true)
    P.nil hs ?_ ?_
  · intro i u v hu _
    simpa
  intro J f w u v d e m _ _ h hd _
  have h₁ : UN m w u := h
  have dbl := h₁.append h₁
  refine (P.ite hd (dbl.cons true) dbl).congr ?_
  intro j
  cases d j <;> simp [two_mul,List.replicate_succ]

theorem BN.of_unary (ha : UN n x a) (hx : Sized n x) : BN n x a := by
  let t (i : I) := List.replicate (a i) true
  let u (_ : I) (k : ℕ) := k.bits
  have bd : Bound (fun p : Steps t => n p.1.1)
      (fun p => (u p.1.1 p.1.2).length) := by
    apply ((ha.size hx).sub (fun p : Steps t => p.1.1)).mono
    intro p
    rw [show u p.1.1 p.1.2 = p.1.2.bits by rfl,Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans p.2.le
  suffices h : P n x (fun i => u i (t i).length) by
    exact h.congr (fun i => by simp [u,t])
  refine P.loop u ha P.nil bd ?_
  let f (p : Steps t) := p.1.1
  let m (p : Steps t) := n (f p)
  let w (p : Steps t) := packWord (x (f p)) p.1.2.bits
  have sw : Sized m w := Sized.pair (hx.sub f) (z:=fun p => p.1.2.bits) bd
  have h : BN m w (fun p => p.1.2) := P.snd P.input
  exact h.inc sw

end P004.Paper.Poly
