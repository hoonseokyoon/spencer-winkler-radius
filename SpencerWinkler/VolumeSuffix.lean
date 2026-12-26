/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.VolumeRank

@[expose] public section

/-!
A residual-capacity proof of the final SW suffix. An allowance r may
overestimate the leader's remaining allowance. Every unfavorable response
reduces this upper bound until no positive allowance survives.
-/
namespace P004.Paper
open Rule

variable {K L E h r n : ℕ}

def swSlots (L h r : ℕ) := (L-1) * 2^h + 2^(h-r)

theorem swSlots_half (L h r : ℕ) :
    (swSlots L (h+1) r + 1) / 2 ≤ swSlots L h r := by
  unfold swSlots
  rw [pow_succ, ← mul_assoc]
  by_cases ht : r ≤ h
  · rw [show h+1-r = h-r+1 by omega, pow_succ]
    omega
  · rw [show h+1-r = 0 by omega, show h-r = 0 by omega, pow_zero]
    omega

theorem swSlots_spend (L h r : ℕ) :
    swSlots L (h+1) (r+1) / 2 + 1 ≤ swSlots L h r := by
  unfold swSlots
  rw [pow_succ, ← mul_assoc, Nat.add_sub_add_right]
  have : 1 ≤ 2^(h-r) := Nat.one_le_pow _ _ (by decide)
  omega

theorem swSlots_hit (L h r : ℕ) (hr : r ≤ h) :
    swSlots L (h+1) r = 2 * swSlots L h r := by
  unfold swSlots
  rw [show h+1-r = h-r+1 by omega, pow_succ, pow_succ]
  ring

/-- An upper bound on the number of errors the possible leader can afford. -/
def FloorLayer (E r : ℕ) (p : ℕ → ℕ) : Prop := ∀ i, i+r < E → p i = 0

theorem floorLayer_spend {p : ℕ → ℕ} (small : ∀ i < E, p i ≤ 1)
    (floor : FloorLayer E (r+1) p) : FloorLayer E r (rankStep p false) := by
  intro i hi
  have := small i (by omega)
  cases i with
  | zero => simp [rankStep, halfSide]; omega
  | succ i =>
    have hz := floor i (by omega)
    simp [rankStep, halfSide, hz]
    omega

theorem sw_suffix_ok (w : List Bool) {p : ℕ → ℕ}
    (hl : 1 ≤ L) (hp : Monotone p) (small : ∀ i < E, p i ≤ 1)
    (floor : FloorLayer E r p) (cap : p E ≤ swSlots L w.length r) :
    w.foldl rankStep p E ≤ L := by
  induction w generalizing p r with
  | nil =>
    simp [swSlots] at cap
    change p E ≤ L
    omega
  | cons b w ih =>
    have small' : ∀ i < E, rankStep p b i ≤ 1 :=
      fun i hi => (rankStep_le_self hp b i).trans (small i hi)
    have floor' : FloorLayer E r (rankStep p b) := by
      intro i hi
      exact Nat.eq_zero_of_le_zero ((rankStep_le_self hp b i).trans (floor i hi).le)
    rw [List.foldl_cons]
    rw [List.length_cons] at cap
    cases b with
    | true =>
      apply ih (rankStep_monotone hp _) small' floor'
      have := swSlots_half L w.length r
      cases E with
      | zero => simp [rankStep, halfSide]; omega
      | succ e =>
        have := small e (by omega)
        simp [rankStep, halfSide]
        omega
    | false =>
      cases r with
      | zero =>
        apply ih (rankStep_monotone hp _) small' floor'
        have := swSlots_half L w.length 0
        cases E with
        | zero => simp [rankStep, halfSide]; omega
        | succ e =>
          have hz := floor e (by omega)
          simp [rankStep, halfSide, hz]
          omega
      | succ r =>
        apply ih (rankStep_monotone hp _) small' (floorLayer_spend small floor)
        have := swSlots_spend L w.length r
        cases E with
        | zero => simp [rankStep, halfSide]; omega
        | succ e =>
          have := small e (by omega)
          simp [rankStep, halfSide]
          omega

theorem sw_suffix_bad_spend (r : ℕ) {p : ℕ → ℕ} (hp : Monotone p) (hr : r ≤ E)
    (leader : 1 ≤ p (E-r)) (bad : swSlots L r r < p E) :
    L < (List.replicate r false).foldl rankStep p E := by
  induction r generalizing p with
  | zero =>
    simp [swSlots] at bad
    change L < p E
    omega
  | succ r ih =>
    rw [List.replicate_succ, List.foldl_cons]
    apply ih (rankStep_monotone hp _) (by omega)
    · rw [rankStep]
      have e : E-r ≠ 0 := by omega
      simp [e, halfSide, show E-r-1 = E-(r+1) by omega]
      omega
    · have u : 1 ≤ p (E-1) := leader.trans (hp (by omega))
      unfold swSlots at bad ⊢
      rw [Nat.sub_self, pow_zero, pow_succ, ← mul_assoc] at bad
      rw [Nat.sub_self, pow_zero]
      simp [rankStep, halfSide, show E ≠ 0 by omega]
      omega

theorem sw_suffix_bad (s : ℕ) {p : ℕ → ℕ} (hp : Monotone p)
    (leader : 1 ≤ p 0) (bad : swSlots L (s+E) E < p E) :
    L < (List.replicate s true ++ List.replicate E false).foldl rankStep p E := by
  induction s generalizing p with
  | zero =>
    rw [zero_add] at bad
    rw [List.replicate_zero, List.nil_append]
    exact sw_suffix_bad_spend E hp le_rfl (by simpa using leader) bad
  | succ s ih =>
    rw [List.replicate_succ, List.cons_append, List.foldl_cons]
    apply ih (rankStep_monotone hp _)
    · simp [rankStep, halfSide]; omega
    · rw [Nat.succ_add, swSlots_hit _ _ _ (by omega)] at bad
      unfold rankStep halfSide
      simp only [↓reduceIte]
      omega

theorem rankRun_leader (hk : 0 < K) (t : ℕ) :
    1 ≤ rankRun K (List.replicate t true) 0 := by
  induction t with
  | zero => exact hk
  | succ t ih =>
    rw [List.replicate_succ', rankRun_append]
    simp [rankStep, halfSide]
    omega

/-- A converse valid without any small-layer hypothesis. -/
theorem sw_prefix_bound {t : ℕ} (hh : E ≤ h) (ok : Can sw L (t+h) K E) :
    rankRun K (List.replicate t true) E ≤ swSlots L h E := by
  by_contra! bad
  obtain ⟨hk,all⟩ := (can_sw_iff _ _ _ _).mp ok
  let u := List.replicate t true
  let v := List.replicate (h-E) true ++ List.replicate E false
  have w := all (u ++ v) (by simp [u,v]; omega)
  have z := sw_suffix_bad (L := L) (E := E) (h-E) (rankRun_monotone K u)
    (rankRun_leader hk t) (by rw [Nat.sub_add_cancel hh]; exact bad)
  rw [rankRun, List.foldl_append] at w
  exact z.not_ge w

end P004.Paper
