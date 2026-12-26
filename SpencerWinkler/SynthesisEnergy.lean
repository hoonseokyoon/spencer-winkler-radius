/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisRow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! A one-step stopping bound. Once the preceding side is flat, all
descents are on the current side and are fully averaged. The potential
increases by at least 1/32 each time and is bounded above by 1/c². -/
namespace P004.Paper.Synthesis
open Finset

variable {p : Vec} {N r : ℕ} {b : Bool} {c : ℚ}

def energy (p : Vec) (N : ℕ) := ∑ i ∈ range N, (p i)^2
def descent (p : Vec) (i : ℕ) := max (p i - p (i+1)) 0
def friction (p : Vec) (N : ℕ) := ∑ i ∈ range N, (descent p i)^2
def potential (c : ℚ) (p : Vec) (N : ℕ) := 1 / (c + energy p N)^2

theorem energy_nonneg (p : Vec) (N : ℕ) : 0 ≤ energy p N :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem friction_nonneg (p : Vec) (N : ℕ) : 0 ≤ friction p N :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem potential_nonneg (c : ℚ) (p : Vec) (N : ℕ) : 0 ≤ potential c p N :=
  div_nonneg (by decide) (sq_nonneg _)

theorem potential_le (p : Vec) (N : ℕ) (hc : 0 < c) : potential c p N ≤ 1/c^2 := by
  have h := energy_nonneg p N
  unfold potential
  apply one_div_le_one_div_of_le (by positivity)
  exact (sq_le_sq₀ hc.le (add_nonneg hc.le h)).mpr (le_add_of_nonneg_right h)

theorem peak_energy (hp : GoodRow p N) {j : ℕ} (hj : j < N) :
    (p j)^4 ≤ 4 * energy p N * friction p N := by
  let f (i : ℕ) := (p (max j i))^2
  have loc (i : ℕ) : f i - f (i+1) ≤ 2 * (p i * descent p i) := by
    have h0 : 0 ≤ p i * descent p i := mul_nonneg (hp.pos i) (le_max_right _ _)
    by_cases h : i < j
    · have eq : f i = f (i+1) := by
        simp only [f,max_eq_left h.le,max_eq_left (Nat.succ_le_of_lt h)]
      rw [eq,sub_self]; exact mul_nonneg (by norm_num) h0
    have hle : j ≤ i := le_of_not_gt h
    simp only [f,max_eq_right hle,max_eq_right (hle.trans (Nat.le_succ i))]
    have h1 : p i - p (i+1) ≤ descent p i := le_max_left _ _
    linarith only [sq_nonneg (p i - p (i+1)),mul_le_mul_of_nonneg_left h1 (hp.pos i)]
  have sumle := sum_le_sum (s:=range N) (fun i _ => loc i)
  rw [sum_range_sub',← mul_sum] at sumle
  simp [f,max_eq_right hj.le,hp.stop N le_rfl] at sumle
  have aux := (sq_le_sq₀ (sq_nonneg (p j)) ((sq_nonneg _).trans sumle)).mpr sumle
  have cs := sum_mul_sq_le_sq_mul_sq (range N) p (descent p)
  unfold energy friction
  linarith only [aux, cs]

theorem energy_max (hp : GoodRow p N) {j : ℕ}
    (peak : ∀ i < N, p i ≤ p j) : energy p N ≤ p j := by
  have h := sum_le_sum (s:=range N) (fun i hi =>
    mul_le_mul_of_nonneg_left (peak i (mem_range.mp hi)) (hp.pos i))
  rw [← sum_mul] at h
  have hmass : ∑ i ∈ range N, p i = 1 := hp.mass
  rw [hmass, one_mul] at h
  simpa only [energy, pow_two] using h

theorem friction_peak (hp : GoodRow p N) {j : ℕ} (hj : j < N)
    (peak : ∀ i < N, p i ≤ p j) (hj0 : 0 < p j) :
    (p j)^3 ≤ 4 * friction p N := by
  apply le_of_mul_le_mul_right _ hj0
  linarith only [peak_energy hp hj,
    mul_le_mul_of_nonneg_right (energy_max hp peak) (friction_nonneg p N)]

/-- The energy lost by transferring uᵢ from rank i+1 to rank i. -/
def saving (p u : Vec) (i : ℕ) := 2*u i*(changeAt p i - u i)

private def boundary (p u : Vec) (i : ℕ) :=
  2 * p i * back u i - (back u i)^2

private theorem disjoint_send (p : Vec) (b : Bool) (c : ℚ) (r i : ℕ) :
    send p b c r i * back (send p b c r) i = 0 := by
  by_cases h : side i = b
  · rw [back_zero h, mul_zero]
  rw [send_ne h, zero_mul]

theorem energy_transfer (p : Vec) (b : Bool) (c : ℚ) (r N : ℕ)
    (stop : Stops p N) :
    (∑ i ∈ range N, saving p (send p b c r) i) ≤
    energy p N - energy (newRow p b c r) N := by
  let u := send p b c r
  have loc (i : ℕ) : (p i)^2 - (newRow p b c r i)^2 =
      saving p u i + (boundary p u i - boundary p u (i+1)) := by
    have h : u i * back u i = 0 := disjoint_send p b c r i
    change (p i)^2 - (p i + u i - back u i)^2 = _
    simp only [saving,changeAt,boundary,show back u (i+1) = u i by rfl]
    linarith only [h]
  have first : boundary p u 0 = 0 := by simp [boundary,back]
  have last : boundary p u N ≤ 0 := by
    rw [boundary,stop N le_rfl]
    linarith only [sq_nonneg (back u N)]
  unfold energy
  rw [← sum_sub_distrib]
  simp only [loc,sum_add_distrib,sum_range_sub',first]
  exact le_add_of_nonneg_right (sub_nonneg.mpr last)

theorem saving_descents (hp : GoodRow p N) (a : Pivot p b c r)
    (flat : Flat p (!b)) (i : ℕ) :
    (descent p i)^2 ≤ 2 * saving p (send p b c r) i := by
  have sn : 0 ≤ saving p (send p b c r) i := by
    unfold saving
    rcases a.between i with ⟨h,h'⟩|⟨h,h'⟩
    · exact mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  by_cases up : p i ≤ p (i+1)
  · rw [descent,max_eq_right (sub_nonpos.mpr up)]
    linarith only [sn]
  have hi : r < i := lt_of_not_ge (fun h => up (hill_up hp.hill a.info.2.1 h))
  have h : side i = b := by
    by_contra hne
    apply up
    exact flat i (by cases b <;> simp_all)
  have hu : send p b c r i = changeAt p i / 2 := by simp [send,h,hi.not_gt,hi.ne']
  rw [saving,hu,changeAt,descent,max_eq_left (sub_nonneg.mpr (le_of_not_ge up))]
  exact le_of_eq (by ring)

theorem energy_progress (hp : GoodRow p N) (a : Pivot p b c r)
    (flat : Flat p (!b)) :
    friction p N ≤ 2 * (energy p N - energy (newRow p b c r) N) := by
  have h := sum_le_sum (s:=range N)
    (fun i _ => saving_descents hp a flat i)
  rw [← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (energy_transfer p b c r N hp.stop) (by decide))


private theorem inverse_square {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (drop : x^3 ≤ 64 * (x-y)) :
    1/x^2 + 1/32 ≤ 1/y^2 := by
  rw [add_comm, ← le_sub_iff_add_le, div_sub_div _ _ (by positivity) (by positivity)]
  rw [div_le_div_iff₀ (by decide) (by positivity)]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_right drop (sq_nonneg y),
    mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x+2*y by linarith)]

theorem energy_drop (hp : GoodRow p N) (a : Pivot p b c r)
    (hr : r+1 < N) (flat : Flat p (!b)) (hc : 0 < c) :
    potential c p N + 1/32 ≤ potential c (newRow p b c r) N := by
  obtain ⟨j,hj,mx⟩ := exists_max_image (range N) p ⟨_,mem_range.mpr hr⟩
  have peak : ∀ i < N, p i ≤ p j := fun i hi => mx i (mem_range.mpr hi)
  have cM := (a.good.trans_le (a.load_le hp)).trans_le (peak _ hr)
  have lower := friction_peak hp (mem_range.mp hj) peak (hc.trans cM)
  have step := energy_progress hp a flat
  have hx := add_pos_of_pos_of_nonneg hc (energy_nonneg p N)
  have hy := add_pos_of_pos_of_nonneg hc (energy_nonneg (newRow p b c r) N)
  apply inverse_square hx hy
  have upper : c + energy p N ≤ 2*p j := by linarith only [cM,energy_max hp peak]
  have cube := pow_le_pow_left₀ hx.le upper 3
  linarith only [cube,lower,step]

end P004.Paper.Synthesis
