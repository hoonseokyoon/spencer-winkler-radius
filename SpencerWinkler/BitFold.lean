/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.WordPoly
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! High-to-low binary folds. At step j the suffix of the clock has
length k. Dropping k-1 low digits reveals the next pair of input bits.
No random access to the representation is assumed. -/
namespace P004.Paper.Poly
variable {I : Type} {n : I → ℕ} {x y z : I → W} {a b : I → ℕ}

theorem BN.const (k : ℕ) : BN n x (fun _ => k) := P.const k.bits

theorem BN.join {c : I → Bool} (ha : BN n x a) (hc : PB n x c) :
    BN n x (fun i => Nat.bit (c i) (a i)) := by
  refine (P.ite hc (ha.cons true) (P.ite ha.empty P.nil (ha.cons false))).congr ?_
  intro i
  dsimp only
  cases c i with
  | true => simp [Nat.bit1_bits]
  | false =>
    rw [Nat.bit_false]
    by_cases h0 : a i = 0
    · simp [h0]
    have nz : ¬ (a i).bits.isEmpty := by
      rw [List.isEmpty_iff_length_eq_zero,Nat.size_eq_bits_len,Nat.size_eq_zero]
      exact h0
    simp [nz,Nat.bit0_bits _ h0]

theorem BN.cond {c : I → Bool} (hc : PB n x c) (ha : BN n x a) (hb : BN n x b) :
    BN n x (fun i => if c i then a i else b i) := by
  exact (P.ite hc ha hb).congr (fun i => by dsimp only; split <;> rfl)

theorem BN.size_bound (ha : BN n x a) (hx : Sized n x) :
    Bound n (fun i => (a i).size) :=
  (ha.size hx).mono (fun i => by rw [Nat.size_eq_bits_len])

theorem BN.drops (ha : BN n x a) (h : P n x y) (hx : Sized n x) :
    P n x (fun i => (a i).bits.drop (y i).length) := by
  refine P.loop (fun i k => (a i).bits.drop k) h ?_ ?_ ?_
  · exact ha.congr (fun i => by simp)
  · exact ((ha.size hx).sub fun p : Steps y => p.1.1).mono (by intro p; simp)
  · have v : P (fun p : Steps y => n p.1.1)
        (fun p => packWord (x p.1.1) ((a p.1.1).bits.drop p.1.2))
        (fun p => (a p.1.1).bits.drop p.1.2) := P.snd P.input
    exact v.tail.congr (fun p => List.tail_drop)

namespace Binary

def high (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => (high a k).div2

theorem high_bits (a k : ℕ) : (high a k).bits = a.bits.drop k := by
  induction k with
  | zero => simp [high]
  | succ k ih => rw [high,Nat.div2_bits_eq_tail,ih,List.tail_drop]

theorem high_end {a k : ℕ} (hk : a.bits.length ≤ k) : high a k = 0 := by
  rw [← Nat.size_eq_zero,← Nat.size_eq_bits_len,high_bits,List.drop_eq_nil_of_le hk]
  rfl

theorem high_le (a k : ℕ) : high a k ≤ a := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h := Nat.bit_bodd_div2 (high a k)
    rw [Nat.bit_val] at h
    rw [high]
    omega

theorem high_digit (a k : ℕ) :
    Nat.bit ((a.bits.drop k).headD false) (high a (k+1)) = high a k := by
  rw [← high_bits, high]
  have h (i : ℕ) : i.bits.headD false = i.bodd := by
    rw [Nat.bodd_eq_bits_head]
    cases i.bits <;> rfl
  rw [h,Nat.bit_bodd_div2]

theorem bitFold (ha : BN n x a) (hb : BN n x b) (hx : Sized n x)
    (F : I → ℕ → ℕ → W) (start : P n x (fun i => F i 0 0))
    {limit : I → ℕ} (bound : Bound n limit)
    (sz : ∀ i u v, u ≤ a i → v ≤ b i → (F i u v).length ≤ limit i)
    (next : ∀ {J : Type} (f : J → I) (w : J → W) (u v : J → ℕ) (d e : J → Bool),
      let m := fun j => n (f j)
      Sized m w → P m w (fun j => x (f j)) →
      P m w (fun j => F (f j) (u j) (v j)) → PB m w d → PB m w e →
      P m w (fun j => F (f j) (Nat.bit (d j) (u j)) (Nat.bit (e j) (v j)))) :
    P n x (fun i => F i (a i) (b i)) := by
  let t (i : I) := (a i).bits ++ (b i).bits
  have clock : P n x t := ha.append hb
  let U i k := high (a i) ((t i).length-k)
  let V i k := high (b i) ((t i).length-k)
  let state i k := packWord ((t i).drop k) (F i (U i k) (V i k))
  have bd : Bound (fun p : Steps t => n p.1.1)
      (fun p => (state p.1.1 p.1.2).length) := by
    refine Sized.pair (y:=fun p : Steps t => (t p.1.1).drop p.1.2)
      (z:=fun p => F p.1.1 (U p.1.1 p.1.2) (V p.1.1 p.1.2)) ?_ ?_
    · exact ((clock.size hx).sub (fun p : Steps t => p.1.1)).mono (by intro p; simp)
    exact (bound.sub (fun p : Steps t => p.1.1)).mono fun p =>
      sz _ _ _ (high_le ..) (high_le ..)
  suffices h : P n x (fun i => state i (t i).length) by
    exact (P.snd h).congr (fun i => by simp [U,V,high])
  refine P.loop state clock ?_ bd ?_
  · refine (clock.pair start).congr ?_
    intro i
    have h₁ : U i 0 = 0 := high_end (by simp [t])
    have h₂ : V i 0 = 0 := high_end (by simp [t])
    simp [state,h₁,h₂]
  let f (p : Steps t) := p.1.1
  let j (p : Steps t) := p.1.2
  let m (p : Steps t) := n (f p)
  let w (p : Steps t) := packWord (x (f p)) (state (f p) (j p))
  have sw : Sized m w := Sized.pair (hx.sub f) (z:=fun p => state (f p) (j p)) bd
  have inp : P m w (fun p => x (f p)) := P.fst P.input
  have st : P m w (fun p => state (f p) (j p)) := P.snd P.input
  let T (p : Steps t) := ((t (f p)).drop (j p)).tail
  have timer : P m w T := st.fst.tail
  have A := BN.drops (inp.trans (P.sub f ha)) timer sw
  have B := BN.drops (inp.trans (P.sub f hb)) timer sw
  have one := next f w (fun p => U (f p) (j p)) (fun p => V (f p) (j p))
    _ _ sw inp st.snd A.head B.head
  refine (timer.pair one).congr ?_
  intro p
  have lt : j p < (t (f p)).length := p.2
  have ht : (T p).length = (t (f p)).length - (j p+1) := by
    simp only [T,List.tail_drop,List.length_drop]
  have hrest : (t (f p)).length - j p = (T p).length+1 := by omega
  change packWord (T p)
    (F (f p) (Nat.bit _ (U (f p) (j p))) (Nat.bit _ (V (f p) (j p)))) =
    state (f p) (j p+1)
  unfold U V
  rw [hrest,high_digit,high_digit,ht]
  simp [state,T,U,V]

end Binary
end P004.Paper.Poly
