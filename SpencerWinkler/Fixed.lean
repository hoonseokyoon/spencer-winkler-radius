/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.ValueBounds

@[expose] public section

/-! The fixed-message theorem for all real attaining paths, including
    paths with zero slots. The upper bound works for *any* legal path's
    own ratio, which will also give the asymptotic converse. -/
namespace P004.Paper.Transfer
noncomputable section
variable {L n K d : ℕ} {v : ℝ} {w : Path}

theorem distance_bin (hd : Distance L n K d) {u : List Bool} (hu : u.length = n) :
    d ≤ bin (rankRun K u) (L+1) := by
  have t := bin_spec (occupied u hd.1)
  by_contra! bad
  have h := ((can_sw_iff ..).mp ((distance_iff hd _).mpr bad)).2 u hu
  exact (Nat.not_succ_le_self L) (t.trans h)

theorem distance_at (hd : Distance L n K d) :
    ∃ u : List Bool, u.length = n ∧ bin (rankRun K u) (L+1) = d := by
  have hn : ¬Can .sw L n K d := fun h => (lt_irrefl d) ((distance_iff hd _).mp h)
  rw [can_sw_iff] at hn
  have ex : ¬ ∀ w : List Bool, w.length = n → rankRun K w d ≤ L :=
    fun h => hn ⟨Nat.zero_lt_of_lt hd.1,h⟩
  push Not at ex
  obtain ⟨u,hu,h⟩ := ex
  exact ⟨u,hu,le_antisymm (bin_le h) (distance_bin hd hu)⟩

theorem fixed_lower (hv : Value L v) (hd : Distance L n K d) :
    (1-v)/2 * n - (↑(L+1 : ℕ):ℝ)*(K-(↑(L+1 : ℕ):ℝ))/2 ≤ d := by
  obtain ⟨u,hu,he⟩ := distance_at hd
  have h := finite_sandwich (Nat.zero_lt_of_lt hd.1) u
  have p := (h L hd.1.le).1
  have q := (h (L+1) hd.1).2
  rw [total_succ,Ydiff u hd.1,he] at q
  have z := cut_le (w:=unitPath u) K L hd.1
  rw [state_zero] at z
  unfold upper at q
  unfold lower at p
  rw [← hu]
  linarith only [p,q,z,value_bound (u:=u) hv]

def penalty (L : ℕ) (w : Path) : ℝ :=
  ((w.length:ℝ) + L * ((w.length:ℝ)+1))/2

theorem attack (hw : Legal w) (ht : 0 < time w) (hj : L+1+w.length ≤ K)
    (hd : Distance L n K d) :
    (d:ℝ) ≤ (1 - scores w L / time w)/2 * n + penalty L w := by
  let k := L+1+w.length
  have hk : L < k := by unfold k;omega
  obtain ⟨u,hu,hg⟩ := grid k n hw ht (i:=L) (Or.inr (by unfold k;omega))
  have d' : d ≤ bin (rankRun k u) (L+1) := by
    by_contra! bad
    have hs := can_sw_mono (Nat.zero_lt_of_lt hk) hj ((distance_iff hd _).mpr bad)
    have t := ((can_sw_iff ..).mp hs).2 u hu
    exact (Nat.not_succ_le_self L) ((bin_spec (occupied u hk)).trans t)
  have dr : (d:ℝ) ≤ bin (rankRun k u) (L+1) := by exact_mod_cast d'
  have h := finite_sandwich (Nat.zero_lt_of_lt hk) u
  have p := (h L hk.le).2
  have q := (h (L+1) hk).1
  rw [total_succ,Ydiff u hk,hu] at q
  unfold upper k at p
  unfold lower at q
  unfold penalty
  push_cast at p
  unfold k at dr hg q
  linarith only [p,q,hg,dr]

theorem hit_bound (hw : Hits L v w) (hj : L+1+w.length ≤ K)
    (hd : Distance L n K d) :
    (d:ℝ) ≤ (1-v)/2 * n + penalty L w := by
  have h := attack hw.1 hw.2.1 hj hd
  rw [hw.2.2, mul_div_cancel_right₀ _ hw.2.1.ne'] at h
  exact h

theorem endpoint (hw : Hits L v w) (hp : 0 < (1-v)/2)
    (h : (L+1+w.length)*2^⌈penalty L w / ((1-v)/2)⌉₊ ≤ K) :
    ¬ Can .sw L n K ⌊(1-v)/2*n⌋₊ := by
  intro win
  let k := L+1+w.length
  let p := (1-v)/2
  let a := ⌈penalty L w / p⌉₊
  let t := min a n
  have hl : L < k := by unfold k; omega
  have w' : Can .sw L (t+(n-t)) K ⌊p*n⌋₊ := by
    rw [Nat.add_sub_of_le (min_le_right a n)]
    exact win
  have h' : k * 2 ^ t ≤ K := le_trans
    (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide) (min_le_left a n))) h
  have good := can_sw_prefix (Nat.zero_lt_of_lt hl) h' w'
  obtain ⟨d,hd⟩ := distance_exists (n:=n-t) hl
  have lt := (distance_iff hd _).mp good
  by_cases hn : n ≤ a
  · have z := distance_le_length hd
    unfold t at z
    omega
  have ha : penalty L w ≤ p * (t:ℝ) := by
    rw [show t = a from min_eq_left (by omega),mul_comm]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have u := hit_bound hw (le_refl k) hd
  rw [Nat.cast_sub (min_le_right a n)] at u
  have g := (Nat.floor_lt (show 0 ≤ p*(n:ℝ) from mul_nonneg hp.le (by positivity))).mp lt
  unfold p at g ha
  linarith

end
end P004.Paper.Transfer

namespace P004.Paper
open Transfer

theorem fixed_messages : FixedMessages := by
  intro L v w hl hv hw
  dsimp only [Nat.add_sub_cancel]
  constructor
  · intro n K h
    obtain ⟨d,hd⟩ := distance_exists (n:=n) (show L < K by omega)
    exact ⟨d,hd,fixed_lower hv hd,hit_bound hw h hd⟩
  · intro n K _ h
    exact endpoint hw (half_pos hl hv) h

end P004.Paper
