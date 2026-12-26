/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Heat
public import SpencerWinkler.RankMargin
public import SpencerWinkler.FluidValues

@[expose] public section

/-! Compare the actual SW threshold with the paper's explicit numerical
    benchmark. No equivalence to an unrestricted threshold is assumed. -/
namespace P004.Paper
open Transfer Rule

namespace Gap
noncomputable section
variable {L : ℕ} {v : ℝ}

theorem den_pos (L : ℕ) : 0 < (2:ℝ)^(L+1)-1 := by
  have h : (1:ℝ) ≤ 2^L := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

theorem complement (L : ℕ) :
    1/2 - benchmark L = 1 / (2 * ((2:ℝ)^(L+1)-1)) := by
  have h := (den_pos L).ne'
  unfold benchmark
  field_simp
  rw [pow_succ]
  ring

/-- Exceeding the benchmark in the fluid game is witnessed by one path. -/
def Surpass (L : ℕ) : Prop :=
  ∃ w : Path, Legal w ∧ 0 < time w ∧ time w < ((2:ℝ)^(L+1)-1)*scores w L

theorem start (hv : Value 3 (65/751)) : Surpass 3 := by
  by_contra! hn
  have h : (65:ℝ)/751 ≤ 1/15 := by
    apply hv.2
    rintro x ⟨w, hw, ht, rfl⟩
    rw [div_le_div_iff₀ ht (by norm_num)]
    by_contra! lt
    apply hn
    refine ⟨w, hw, ht, ?_⟩
    norm_num
    linarith
  norm_num at h

theorem extend (h : Surpass L) : Surpass (L+1) := by
  obtain ⟨w, hw, ht, win⟩ := h
  let z := state 0 w
  let b := decide (L%2 = 1)
  let d := z L / 2
  let a := (2:ℝ)^(L+1)
  have win' : time w < (a-1)*z L := by
    rw [← state_zero] at win
    exact win
  have nn : 0 ≤ d := div_nonneg (state_nonneg hw _) (by norm_num)
  have len : time (w ++ [(b,d)]) = time w + d := by simp [time]
  have ht' : 0 < time (w ++ [(b,d)]) := by rw [len]; linarith
  have next : d ≤ scores (w ++ [(b,d)]) (L+1) := by
    rw [← state_zero, app, right_value (show decide (L%2 = 1) = b from rfl) (Nat.succ_ne_zero _)]
    have hz : 0 ≤ z (L+1) := state_nonneg hw _
    change d ≤ min (z (L+1) + d) ((z L + z (L+1))/2)
    unfold d
    exact le_min (by linarith) (by linarith)
  refine ⟨w ++ [(b,d)], ?_, ht', ?_⟩
  · intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with m | rfl
    · exact hw y m
    · exact nn
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left next (den_pos _).le)
  rw [len, pow_succ]
  change time w + d < (a*2-1)*d
  unfold d
  linarith

theorem strict (hv : Value L v) (h : Surpass L) : (1-v)/2 < benchmark L := by
  obtain ⟨w,hw,ht,hs⟩ := h
  have ge := (div_le_iff₀ ht).mp (hv.1 ⟨w,hw,ht,rfl⟩)
  have lt : 1 / ((2:ℝ)^(L+1)-1) < v := by
    rw [div_lt_iff₀ (den_pos L)]
    apply lt_of_mul_lt_mul_right _ ht.le
    rw [one_mul, mul_right_comm, mul_comm _ ((2:ℝ)^(L+1)-1)]
    exact hs.trans_le (mul_le_mul_of_nonneg_left ge (den_pos _).le)
  have h := complement L
  rw [show 1/(2*((2:ℝ)^(L+1)-1)) = (1/(2^(L+1)-1 : ℝ))/2 by rw [div_div, mul_comm]] at h
  linarith

theorem bounds (hl : 2 ≤ L) (hv : Value L v) :
    1 / (24+64*((L/2 : ℕ) : ℝ)) ≤ 1/2-(1-v)/2 ∧
    1/2-(1-v)/2 ≤ 1 / (4*(L:ℝ)+2) := by
  have lo := heat_lower hl hv
  have hi := value_cap hv
  rw [show 24+64*((L/2 : ℕ) : ℝ) = (12+32*((L/2 : ℕ) : ℝ))*2 by ring,
    show 4*(L:ℝ)+2 = (2*L+1)*2 by ring, ← div_div, ← div_div]
  constructor <;> linarith

theorem growth (hl : 8 ≤ L) : 56*(L:ℝ) ≤ (2:ℝ)^(L+1)-1 := by
  induction L,hl using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have lo : (8:ℝ) ≤ n := by exact_mod_cast h
    rw [pow_succ _ (n+1), Nat.cast_succ]
    linarith

theorem order (hl : 8 ≤ L) (hv : Value L v) :
    (1/112) / (L:ℝ) ≤ benchmark L - (1-v)/2 ∧
    benchmark L - (1-v)/2 ≤ 1 / (L:ℝ) := by
  have hL : (8:ℝ) ≤ L := by exact_mod_cast hl
  have hpos : 0 < (L:ℝ) := by linarith
  have hm : 2*((L/2 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * (L/2) ≤ L)
  obtain ⟨lo,hi⟩ := bounds (by omega) hv
  have h := (one_div_le_one_div_of_le
    (a := 24+64*((L/2 : ℕ) : ℝ)) (b := 56*L) (by positivity) (by linarith)).trans lo
  have h' := hi.trans (one_div_le_one_div_of_le (a := (L:ℝ)) hpos (by linarith))
  have t : 1/2 - benchmark L ≤ 1 / (112*(L:ℝ)) := by
    rw [complement]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [growth hl])
  have t' : 0 ≤ 1/2-benchmark L := by
    rw [complement]
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (den_pos L).le)
  rw [← div_div] at h t
  rw [show (1/56 : ℝ)/L = 2*((1/112 : ℝ)/L) by ring] at h
  constructor <;> linarith

end
end Gap

theorem comparison_of_values (ha : A) (vone : Value 1 (1/3))
    (vtwo : Value 2 (1/7)) (vthree : Value 3 (65/751)) : Comparison := by
  have high : ∀ L : ℕ, 3 ≤ L → Gap.Surpass L := by
    intro L hl
    induction L,hl using Nat.le_induction with
    | base => exact Gap.start vthree
    | succ L _ ih => exact Gap.extend ih
  constructor
  · intro L hl
    obtain ⟨v,hv,red⟩ := (ha L hl).2
    have strict : 3 ≤ L → (1-v)/2 < benchmark L := fun h => Gap.strict hv (high L h)
    refine ⟨(1-v)/2, red.1, ⟨?_, ?_⟩, strict, fun h => Gap.bounds h hv⟩
    · intro eq
      by_contra! ge
      exact (strict ge).ne eq
    · intro small
      rcases (show L = 1 ∨ L = 2 from by omega) with rfl | rfl
      · rw [value_unique hv vone]
        norm_num [benchmark]
      · rw [value_unique hv vtwo]
        norm_num [benchmark]
  · refine ⟨1/112,1,by norm_num,by norm_num,8,by decide,?_⟩
    intro L hl
    obtain ⟨v,hv,red⟩ := (ha L (by omega)).2
    exact ⟨(1-v)/2, red.1, Gap.order hl hv⟩

/-- The comparison and all finite games depend only on the reduction and
    the three small fluid values. The general algorithm is unnecessary. -/
theorem c_of_values (ha : A) (vone : Value 1 (1/3))
    (vtwo : Value 2 (1/7)) (vthree : Value 3 (65/751)) : C :=
  ⟨comparison_of_values ha vone vtwo vthree, finite_results⟩

theorem c_of_a (ha : A) : C :=
  c_of_values ha fluid_one fluid_two fluid_three


end P004.Paper
