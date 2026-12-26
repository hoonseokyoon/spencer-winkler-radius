/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisSpec
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-! Bit size of the rational backward test. All entries at generation t
have denominator dividing c.den * 2^t. Partial sums therefore have the
same denominator bound even when reconstructed from their reduced ratios. -/
namespace P004.Paper.Synthesis
open Finset
variable {p : Vec} {D N n r i j k L t f : ℕ} {b : Bool} {c x y : ℚ}

def Grid (D : ℕ) (x : ℚ) := x.den ∣ D
def GridRow (D : ℕ) (p : Vec) := ∀ i, Grid D (p i)

theorem Grid.zero (D : ℕ) : Grid D 0 := by simp [Grid]
theorem Grid.one (D : ℕ) : Grid D 1 := by simp [Grid]
theorem Grid.add (h : Grid D x) (g : Grid D y) : Grid D (x+y) :=
  (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd h g)
theorem Grid.sub (h : Grid D x) (g : Grid D y) : Grid D (x-y) :=
  (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd h g)
theorem Grid.double (h : Grid D x) : Grid (D*2) x := dvd_mul_of_dvd_left h _
theorem Grid.half (h : Grid D x) : Grid (D*2) (x/2) := by
  rw [div_eq_mul_one_div]
  exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul h (by rw [one_div, Rat.den_inv]; norm_num))

theorem GridRow.change (h : GridRow D p) (i : ℕ) :
    Grid D (changeAt p i) := (h (i+1)).sub (h i)

theorem GridRow.rise_grid (h : GridRow D p) (b : Bool) (i : ℕ) : Grid D (rise p b i) := by
  unfold rise
  split
  · rcases le_total (changeAt p i) 0 with le|le
    · rw [max_eq_right le]; exact Grid.zero D
    · rw [max_eq_left le]; exact h.change _
  exact Grid.zero D

theorem GridRow.load_grid (h : GridRow D p) (b : Bool) (r : ℕ) : Grid D (load p b r) := by
  induction r with
  | zero =>
    rw [load,sum_range_zero,add_zero]
    cases b
    · exact Grid.zero D
    exact h 0
  | succ r ih =>
    rw [load_succ]
    exact ih.add (h.rise_grid _ _)

theorem GridRow.send_grid (h : GridRow D p) (hc : Grid D c) (b : Bool) (r i : ℕ) :
    Grid (D*2) (send p b c r i) := by
  unfold send
  split
  · split
    · exact Grid.zero _
    split
    · exact ((h.load_grid _ _).sub hc).half
    · exact (h.change i).half
  exact Grid.zero _

theorem GridRow.next (h : GridRow D p) (hc : Grid D c) (b : Bool) (r : ℕ) :
    GridRow (D*2) (newRow p b c r) := by
  intro i
  apply ((h i).double.add (h.send_grid hc b r i)).sub
  cases i with
  | zero => exact Grid.zero _
  | succ i => exact h.send_grid hc b r i

theorem GoodRow.le_one (hp : GoodRow p N) (i : ℕ) : p i ≤ 1 := by
  by_cases hi : i < N
  · rw [← hp.mass]
    exact single_le_sum (f:=p) (fun j _ => hp.pos j) (mem_range.mpr hi)
  rw [hp.stop i (by omega)]
  norm_num

theorem GoodRow.load_unit (hp : GoodRow p N) (b : Bool) (r : ℕ) :
    0 ≤ load p b r ∧ load p b r ≤ 1 := by
  have lo : 0 ≤ load p b 0 := by cases b <;> simp [load,root,hp.pos]
  refine ⟨lo.trans (load_mono _ _ (Nat.zero_le _)),?_⟩
  by_contra! gt
  have one : root p b ≤ 1 := by cases b <;> simp [root,hp.le_one]
  obtain ⟨r,_,a⟩ := pivot_exists one gt
  exact a.good.not_ge ((a.load_le hp).trans (hp.le_one _))

theorem Grid.size (h : Grid D x) (hd : 0 < D) (lo : 0 ≤ x) (hi : x ≤ 1) :
    x.num.natAbs.size ≤ D.size ∧ x.den.size ≤ D.size := by
  have hn : (x.num:ℚ) ≤ x.den := by
    rw [← Rat.den_mul_eq_num]
    exact mul_le_of_le_one_right (by positivity) hi
  have hn' : x.num ≤ (x.den:ℤ) := by exact_mod_cast hn
  have nonneg := Rat.num_nonneg.mpr lo
  have le : x.num.natAbs ≤ x.den := by omega
  have bound := Nat.size_le_size (Nat.le_of_dvd hd h)
  exact ⟨(Nat.size_le_size le).trans bound,bound⟩

theorem Grid.bitlen (h : Grid (c.den*2^t) x) (lo : 0 ≤ x) (hi : x ≤ 1) :
    x.num.natAbs.bits.length ≤ c.den.bits.length+t ∧
    x.den.bits.length ≤ c.den.bits.length+t := by
  have cp : 0 < c.den := Nat.pos_of_ne_zero c.den_ne_zero
  have len : (c.den*2^t).size = c.den.size+t := by
    rw [← Nat.shiftLeft_eq,Nat.size_shiftLeft c.den_ne_zero]
  simp only [Nat.size_eq_bits_len, ← len]
  exact h.size (by positivity) lo hi

theorem grid_cost (c : ℚ) (t : ℕ) : Grid (c.den*2^t) c :=
  dvd_mul_right _ _

theorem unit_grid (L D : ℕ) : GridRow D (unit L) := by
  intro i
  unfold unit
  split
  · exact Grid.one _
  exact Grid.zero _
end P004.Paper.Synthesis
