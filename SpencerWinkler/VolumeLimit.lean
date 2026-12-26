/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.VolumeFinite

@[expose] public section

/-! D with no assumptions on A, B, C, or on the law for unrestricted
positive-rate codes. We keep the suffix length fixed while n grows.
An integral degree estimate suffices to take the second limit. -/
namespace P004.Paper
open Filter Topology Rule

variable {L K h t e E : ℕ} {mode : Rule}

theorem volume_mesh (t h E : ℕ) : volume (t+h) E ≤ volume h E * 2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_add, pow_succ, ← mul_assoc]
    cases E with
    | zero => rw [volume_zero] at ih ⊢; omega
    | succ e =>
      rw [volume_pascal]
      have : volume (t+h) e ≤ volume (t+h) (e+1) := volume_mono_E _ (Nat.le_succ e)
      omega

def slotError (h e : ℕ) := (e+4)*volume h (e+1)

theorem slotError_upper (h e : ℕ) : e+2+h ≤ slotError h e := by
  have vh : h+1 ≤ volume h (e+1) := by
    have := volume_mono_E h (show 1 ≤ e+1 by omega)
    simpa [volume, Finset.sum_range_succ, add_comm] using this
  have vp := Nat.le_mul_of_pos_right (e+3) (volume_pos h (e+1))
  unfold slotError
  rw [Nat.succ_mul]
  omega

theorem slotError_lower (h e : ℕ) :
    volume h (e+1) + (e+2 + volume h (e+1)) ≤ slotError h e := by
  have vp := Nat.le_mul_of_pos_right (e+2) (volume_pos h (e+1))
  unfold slotError
  rw [Nat.succ_mul, Nat.succ_mul]
  omega

theorem maximum_slots (hl : 1 ≤ L) (hh : e+1 ≤ h) (ht : suffixCut L e h < t)
    (best : Maximum mode L (t+h) (e+1) K) :
    K * volume (t+h) (e+1) ≤ (slots mode L h (e+1) + slotError h e) * 2^t ∧
    slots mode L h (e+1) * 2^t ≤ K * volume (t+h) (e+1) + slotError h e * 2^t := by
  constructor
  · exact (slots_necessary hh ht best.1).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (slotError_upper h e) _))
  · by_contra! small
    have fit : (K+1) * volume (t+h) (e+1) + (e+2 + volume h (e+1)) * 2^t ≤
        slots mode L h (e+1) * 2^t := by
      have v := volume_mesh t h (e+1)
      have err := Nat.mul_le_mul_right (2^t) (slotError_lower h e)
      rw [add_mul] at err
      rw [Nat.succ_mul]
      omega
    exact Nat.not_succ_le_self K (best.2 (K+1) (slots_suffice hl (Nat.succ_pos _) ht fit))

noncomputable def fillTarget (mode : Rule) (L E : ℕ) : ℝ := match mode with
  | sw => (L:ℝ)-1+1/2^E
  | free => (L:ℝ)

theorem slots_target (mode : Rule) (hl : 1 ≤ L) (hh : E ≤ h) :
    (slots mode L h E : ℝ) / 2^h = fillTarget mode L E := by
  cases mode with
  | free =>
    simp only [slots, fillTarget, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ _ (by positivity)
  | sw =>
    simp only [slots, swSlots, fillTarget, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hl, Nat.cast_one, Nat.cast_ofNat]
    rw [add_div, mul_div_cancel_right₀ _ (by positivity)]
    congr 1
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← pow_add, Nat.sub_add_cancel hh, one_mul]

theorem dist_slots {x a b : ℕ} (hu : x ≤ (a+b) * 2^t)
    (hl : a * 2^t ≤ x + b * 2^t) (h : ℕ) :
    dist ((x:ℝ) / 2^(t+h)) ((a:ℝ) / 2^h) ≤ (b:ℝ) / 2^h := by
  have shift (z : ℕ) : (z:ℝ) / 2^h = ((z:ℝ) * 2^t) / 2^(t+h) := by
    rw [add_comm t h, pow_add, mul_div_mul_right _ _ (by positivity)]
  rw [Real.dist_eq, shift a, shift b, ← sub_div, abs_div,
    abs_of_pos (show (0:ℝ) < 2^(t+h) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  have hu' : (x:ℝ) ≤ ((a:ℝ) + b) * 2^t := by exact_mod_cast hu
  have hl' : (a:ℝ) * 2^t ≤ x + (b:ℝ) * 2^t := by exact_mod_cast hl
  rw [add_mul] at hu'
  constructor <;> linarith

theorem maximum_fill_dist {M : ℕ → ℕ} (hl : 1 ≤ L) (hh : e+1 ≤ h)
    (ht : suffixCut L e h < t) (best : Maximum mode L (t+h) (e+1) (M (t+h))) :
    dist (fill (e+1) M (t+h)) (fillTarget mode L (e+1)) ≤ (slotError h e : ℝ)/2^h := by
  obtain ⟨upper,lower⟩ := maximum_slots hl hh ht best
  have bound := dist_slots upper lower h
  rw [slots_target mode hl hh, Nat.cast_mul, mul_comm (M (t+h) : ℝ)] at bound
  exact bound

theorem slotError_small (e : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℕ, e+1 ≤ h ∧ (slotError h e : ℝ) / 2^h < ε := by
  let c := (e+4) * (2*(e+1)+1)
  obtain ⟨u,hu⟩ := exists_nat_gt ((c:ℝ) / ε)
  let h := u + (e+1)
  refine ⟨h, Nat.le_add_left _ _, ?_⟩
  have hc : (c:ℝ) < (h:ℝ) * ε := (div_lt_iff₀ he).mp
    (hu.trans_le (by exact_mod_cast (Nat.le_add_right u (e+1))))
  have bound : h * slotError h e ≤ c * 2^h := by
    calc
      _ = (e+4) * (h * volume h (e+1)) := by unfold slotError; ring
      _ ≤ (e+4) * ((2*(e+1)+1) * volume h (e+1+1)) :=
        Nat.mul_le_mul_left _ (volume_degree _ _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ (volume_le_all _ _)
  have bound' : (h:ℝ) * slotError h e ≤ (c:ℝ) * 2^h := by exact_mod_cast bound
  apply (div_lt_iff₀ (by positivity)).mpr
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ h by positivity)
  rw [← mul_assoc]
  exact bound'.trans_lt (mul_lt_mul_of_pos_right hc (by positivity))

theorem maximum_fill_limit {M : ℕ → ℕ} (hl : 1 ≤ L) (he : 1 ≤ E)
    (best : ∀ n, Maximum mode L n E (M n)) :
    Tendsto (fill E M) atTop (𝓝 (fillTarget mode L E)) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : E ≠ 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h,hh,small⟩ := slotError_small e hε
  filter_upwards [eventually_ge_atTop (suffixCut L e h + h + 1)] with n hn
  let t := n-h
  have ht : suffixCut L e h < t := by dsimp [t]; omega
  have hn' : n = t+h := by dsimp [t]; omega
  rw [hn']
  exact (maximum_fill_dist hl hh ht (best (t+h))).trans_lt small

/-- The fixed-error theorem, including existence of maxima at every
    length and the limit of their ratio. -/
theorem theoremD : D := by
  intro L E hl he
  choose S hs using fun n => maximum_exists sw hl n E
  choose F hf using fun n => maximum_exists free hl n E
  have a : Tendsto (fill E S) atTop (𝓝 ((L:ℝ)-1+1/2^E)) :=
    maximum_fill_limit hl he hs
  have b : Tendsto (fill E F) atTop (𝓝 (L:ℝ)) :=
    maximum_fill_limit hl he hf
  refine ⟨S,F,fun n => ⟨hs n,hf n⟩,a,b,?_⟩
  apply (a.div b (by exact_mod_cast (show L ≠ 0 by omega))).congr'
  filter_upwards with n
  change fill E S n / fill E F n = _
  unfold fill
  rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _
    (by exact_mod_cast (volume_pos n E).ne')]

end P004.Paper
