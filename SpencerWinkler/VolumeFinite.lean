/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.VolumeSuffix

@[expose] public section

/-!
Two-sided finite estimates, with uniform thresholds in the number of messages.
For E=e+1, a fixed h and t sufficiently large relative to e,h,L, each
successful count is close to the unrounded slot estimate divided by the
mesh. Conversely any count below the estimate by our explicit error works.
-/
namespace P004.Paper
open Rule Finset

variable {L e K t h E : ℕ}

def suffixCut (L e h : ℕ) : ℕ :=
  (e+1)*(e+1) + (2*e+1)*L*2^((e+1)*(e+1)+h)

theorem volume_thin (ht : suffixCut L e h < t)
    (budget : K * volume (t+h) (e+1) ≤ L * 2^(t+h)) :
    K * volume (t+h) e < 2^(t-(e+1)*(e+1)) := by
  let d := (e+1)*(e+1)
  change d + (2*e+1)*L*2^(d+h) < t at ht
  have hd : d ≤ t := by omega
  have hcut : (2*e+1)*L*2^(d+h) < t+h := by omega
  have heq : 2^(t+h) = 2^(d+h) * 2^(t-d) := by
    rw [← pow_add, show d+h+(t-d) = t+h by omega]
  have bound : (t+h) * (K * volume (t+h) e) < (t+h) * 2^(t-d) := by
    calc
      _ = K * ((t+h) * volume (t+h) e) := by ring
      _ ≤ K * ((2*e+1) * volume (t+h) (e+1)) := Nat.mul_le_mul_left _ (volume_degree _ _)
      _ = (2*e+1) * (K * volume (t+h) (e+1)) := by ring
      _ ≤ (2*e+1) * (L * 2^(t+h)) := Nat.mul_le_mul_left _ budget
      _ = ((2*e+1)*L*2^(d+h)) * 2^(t-d) := by rw [heq]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hcut (by positivity)
  exact Nat.lt_of_mul_lt_mul_left bound

theorem prefix_one_spare (ht : suffixCut L e h < t)
    (budget : K * volume (t+h) (e+1) ≤ L * 2^(t+h)) (w : List Bool) (hw : w.length = t) :
    rankRun K w e ≤ 1 := by
  let d := (e+1)*(e+1)
  let u := w.take (t-d)
  let v := w.drop (t-d)
  have hd : d ≤ t := by unfold suffixCut at ht; dsimp [d]; omega
  have hu : u.length = t-d := by simp [u,hw]
  have hv : v.length = d := by simp [v,hw]; omega
  have thin : K * volume u.length e < 2^u.length := by
    rw [hu]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (volume_mono_n _ (by omega)))
      (volume_thin ht budget)
  have low : rankRun K u e ≤ e+1 := by
    have ineq := (rankRun_volume K u e).1
    by_contra! hh
    have gt := Nat.mul_le_mul_right (2^u.length) (show e+1+1 ≤ rankRun K u e by omega)
    rw [add_mul, one_mul] at gt
    omega
  have := rankRun_one_spare v e low hv.ge
  rwa [show u ++ v = w from List.take_append_drop _ _] at this

def slots (mode : Rule) (L h E : ℕ) := match mode with
  | sw => swSlots L h E
  | free => L * 2^h

theorem slots_le (mode : Rule) (hl : 1 ≤ L) (h E : ℕ) :
    slots mode L h E ≤ L * 2^h := by
  cases mode with
  | free => exact le_rfl
  | sw =>
    simp only [slots, swSlots]
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.sub_le h E)
    have u := congrArg (fun z => z * 2^h) (Nat.sub_add_cancel hl)
    simp only [add_mul, one_mul] at u
    omega

theorem run_nonneg_all {x : Fin K → ℤ} (hx : ∀ i, 0 ≤ x i) (a : Strategy (Fin K))
    (w : List Bool) : ∀ i, 0 ≤ run a x w i := by
  induction w generalizing x a with
  | nil => exact hx
  | cons b w ih =>
    apply ih (a := after a b) (x := move a x b)
    intro i
    have := hx i
    unfold move
    split <;> omega

theorem tree_weight_one {x : Fin K → ℤ} (hx : ∀ i, 0 ≤ x i) (hs : cdf x e ≤ 1)
    (h : ℕ) : treeWeight h (e+1 : ℕ) x ≤ volume h (e+1) + cdf x (e+1) := by
  have heq : spare (e+1 : ℕ) x = univ.filter (fun i => x i ≤ (e : ℤ)) := by
    ext i
    simp [spare]
    omega
  have high : reserved h (e+1 : ℕ) x 0 ≤ volume h (e+1) := by
    unfold reserved
    refine (sum_le_card_nsmul _ _ (volume h (e+1)) ?_).trans ?_
    · intro i _
      unfold leafWeight
      split
      · have := hx i
        apply volume_mono_E
        omega
      · exact Nat.zero_le _
    · rw [heq, smul_eq_mul]
      simpa [cdf] using Nat.mul_le_mul_right (volume h (e+1)) hs
  have low : (tight (e+1 : ℕ) x).card ≤ cdf x (e+1) := by
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.le⟩
  rw [tree_weight_decompose]
  exact Nat.add_le_add high low

theorem slots_suffice {mode : Rule} (hl : 1 ≤ L) (hk : 0 < K) (ht : suffixCut L e h < t)
    (fit : K * volume (t+h) (e+1) + (e+2 + volume h (e+1)) * 2^t ≤
      slots mode L h (e+1) * 2^t) : Can mode L (t+h) K (e+1) := by
  have budget : K * volume (t+h) (e+1) ≤ L * 2^(t+h) := by
    refine (Nat.le_add_right _ _).trans (fit.trans ?_)
    rw [add_comm t h, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (slots_le _ hl _ _)
  have counts (w : List Bool) (hw : w.length = t) :
      rankRun K w (e+1) + volume h (e+1) ≤ slots mode L h (e+1) := by
    have hh := (rankRun_volume K w (e+1)).1
    rw [hw, show e+1+1=e+2 by omega] at hh
    have upper := Nat.mul_le_mul_left K (volume_mono_n (e+1) (Nat.le_add_right t h))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^t by positivity)
    rw [add_mul]
    rw [add_mul] at fit
    omega
  cases mode with
  | sw =>
    refine (can_sw_iff _ _ _ _).mpr ⟨hk, ?_⟩
    intro w hw
    let u := w.take t
    let v := w.drop t
    have hu : u.length = t := by simp [u,hw]
    have hv : v.length = h := by simp [v,hw]
    have sp := prefix_one_spare ht budget u hu
    have room : rankRun K u (e+1) ≤ swSlots L v.length (e+1) := by
      rw [hv]
      exact (Nat.le_add_right _ _).trans (counts u hu)
    have result := sw_suffix_ok v hl (rankRun_monotone _ _)
      (fun i hi => (rankRun_monotone K u (Nat.le_of_lt_succ hi)).trans sp)
      (r := e+1) (fun i hi => by omega) room
    rw [← show u ++ v = w from List.take_append_drop _ _, rankRun, List.foldl_append]
    exact result
  | free =>
    obtain ⟨a,ha⟩ := pure_exists t K
    have ext : ∀ w : List Bool, w.length = t →
        ∃ v, Winner L h (e+1 : ℕ) v (run a (fun _ => 0) w) := by
      intro w hw
      obtain ⟨u,hu,he⟩ := cdf_replay ha w hw.le
      have sp : cdf (run a (fun _ => 0) w) e ≤ 1 := by
        rw [he]; exact prefix_one_spare ht budget u (hu.trans hw)
      apply winner_one_spare hl
      · have hz : spare (e+1 : ℕ) (run a (fun _ => 0) w) =
            univ.filter (fun i => run a (fun _ => 0) w i ≤ (e : ℤ)) := by
          ext i; simp [spare]; omega
        rw [hz]
        exact sp
      · refine (tree_weight_one (run_nonneg_all (fun _ => le_rfl) a w) sp h).trans ?_
        rw [he, add_comm]
        exact counts u (hu.trans hw)
    obtain ⟨v,win⟩ := free_prefix _ a ext
    exact ⟨hk, v, (fun bad => by cases bad), win⟩

theorem slots_necessary {mode : Rule} (hh : e+1 ≤ h) (ht : suffixCut L e h < t)
    (ok : Can mode L (t+h) K (e+1)) :
    K * volume (t+h) (e+1) ≤ (slots mode L h (e+1) + (e+2+h)) * 2^t := by
  have budget := can_volume ok
  cases mode with
  | free =>
    rw [pow_add, mul_comm (2^t), ← mul_assoc] at budget
    rw [add_mul]
    exact budget.trans (Nat.le_add_right _ _)
  | sw =>
    have hb := sw_prefix_bound hh ok
    have b := (rankRun_volume K (List.replicate t true) (e+1)).2
    rw [List.length_replicate] at b
    have z := b.trans (Nat.mul_le_mul_right (2^t) (Nat.add_le_add_right hb (e+2)))
    have u := Nat.mul_le_mul_left K (volume_shift t h e)
    have thin := (volume_thin ht budget).le.trans
      (Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.sub_le _ _))
    have v := Nat.mul_le_mul_left h thin
    rw [mul_add, mul_left_comm K h] at u
    change K * volume (t+h) (e+1) ≤ (swSlots L h (e+1) + (e+2+h)) * 2^t
    rw [← add_assoc, add_mul]
    exact u.trans (Nat.add_le_add z v)

end P004.Paper
