/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.RankGame
public import SpencerWinkler.VolumeFree
public import SpencerWinkler.Consequences

@[expose] public section

/-! First separations for list sizes 1, 2 and 3.
    A two-layer certificate for unrestricted encoders and a full branching
    check on cumulative populations for SW. All finite arithmetic is
    reduced by the kernel; neither game is taken as an extra hypothesis. -/
namespace P004.Paper
open Rule Finset
variable {L n K E : ℕ} {x : Fin K → ℤ}

namespace FiniteRank

theorem split_total (x : Fin K → ℤ) (a : Strategy (Fin K)) (e : ℕ) :
    (sideSet x a true e).card + (sideSet x a false e).card = cdf x e := by
  have hs : Disjoint (sideSet x a true e) (sideSet x a false e) := by
    apply disjoint_left.mpr
    intro i hi hj
    have h := (mem_filter.mp hi).2.2
    have h' := (mem_filter.mp hj).2.2
    simp_all
  rw [← card_union_of_disjoint hs]
  apply congrArg Finset.card
  ext i
  cases h : a [] i <;> simp [sideSet, h]

theorem split_exists (x : Fin K → ℤ) {p r : ℕ}
    (hp : p ≤ cdf x 0) (hr : r ≤ cdf x 1 - cdf x 0) :
    ∃ a : Strategy (Fin K),
      (sideSet x a true 0).card = p ∧ (sideSet x a true 1).card = p+r := by
  let valid := fun e : ℕ => univ.filter (fun i => x i ≤ (e : ℤ))
  have sub : valid 0 ⊆ valid 1 := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, le_trans (mem_filter.mp hi).2 (by decide : (0:ℕ) ≤ (1:ℤ))⟩
  obtain ⟨P, sP, hP⟩ := exists_subset_card_eq (show p ≤ (valid 0).card from hp)
  obtain ⟨R, sR, hR⟩ := exists_subset_card_eq
    (show r ≤ (valid 1 \ valid 0).card by rw [card_sdiff_of_subset sub]; exact hr)
  have d : Disjoint P R := disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp (sR hj)).2 (sP hi)
  let a : Strategy (Fin K) := fun _ i => decide (i ∈ P ∪ R)
  have eq (i : Fin K) (e : ℕ) :
      i ∈ sideSet x a true e ↔ i ∈ valid e ∧ i ∈ P ∪ R := by
    simp [sideSet, valid, a]
  have c₀ : sideSet x a true 0 = P := by
    ext i
    rw [eq, mem_union]
    exact ⟨fun h => h.2.resolve_right (fun hr => (mem_sdiff.mp (sR hr)).2 h.1),
      fun h => ⟨sP h, Or.inl h⟩⟩
  have c₁ : sideSet x a true 1 = P ∪ R := by
    ext i
    rw [eq, mem_union]
    exact ⟨fun h => h.2, fun h => ⟨h.elim (fun h' => sub (sP h'))
      (fun h' => (mem_sdiff.mp (sR h')).1), h⟩⟩
  exact ⟨a, by rw [c₀, hP], by rw [c₁, card_union_of_disjoint d, hP, hR]⟩

/-- The two inputs are cumulative counts. Protect ceil(c/2) clean messages
    and give the first child as many remaining one-error messages as fit. -/
def twoLayer (L : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, u => decide (u ≤ L)
  | q+1, c, u =>
    let p := (c+1)/2
    let r := min (u-c) (L*2^q - q*p - c)
    twoLayer L q p (c+r) && twoLayer L q (c-p) (u-r)

theorem twoLayer_sound (hx : ∀ i, 0 ≤ x i)
    (hc : twoLayer L n (cdf x 0) (cdf x 1) = true) :
    ∃ a, Winner L n (↑(1:ℕ)) a x := by
  induction n generalizing x with
  | zero =>
    refine ⟨fun _ _ => false, winner_iff_cdf.mpr ?_⟩
    intro w hw
    have : w = [] := List.eq_nil_of_length_eq_zero hw
    subst w
    simpa [twoLayer, run] using hc
  | succ q ih =>
    let p := (cdf x 0 + 1) / 2
    let r := min (cdf x 1 - cdf x 0) (L*2^q - q*p - cdf x 0)
    have hp : p ≤ cdf x 0 := by unfold p; omega
    have hr : r ≤ cdf x 1 - cdf x 0 := min_le_left _ _
    obtain ⟨a, h₀, h₁⟩ := split_exists x hp hr
    have c₀ := split_total x a 0
    have c₁ := split_total x a 1
    rw [twoLayer, Bool.and_eq_true] at hc
    apply join_winners x a
    intro b
    apply ih (rank_move_nonneg hx a b)
    rw [cdf_move_zero _ hx, cdf_move_succ]
    cases b with
    | true =>
      rw [h₀, show (sideSet x a true 1).card + (sideSet x a (!true) 0).card =
        cdf x 0 + r by simp only [Bool.not_true]; omega]
      exact hc.1
    | false =>
      rw [show (sideSet x a false 0).card = cdf x 0 - p by omega,
        show (sideSet x a false 1).card + (sideSet x a (!false) 0).card =
          cdf x 1 - r by simp only [Bool.not_false]; omega]
      exact hc.2

theorem free_of_check (hk : 0 < K) (h : twoLayer L n K K = true) :
    Can free L n K 1 := by
  obtain ⟨a, ha⟩ := twoLayer_sound (L := L) (n := n) (x := fun _ : Fin K => 0)
    (fun _ => le_rfl) (by rw [cdf_zero]; exact h)
  exact ⟨hk, a, by simp, ha⟩

theorem one_weight (n : ℕ) (a : Strategy (Fin K)) (b : Bool) :
    treeWeight n (↑(1:ℕ)) (move a (fun _ => 0) b) =
      K + n * (sideSet (fun _ => 0) a b 0).card := by
  have h1 : volume n 1 = 1+n := by
    unfold volume
    rw [sum_range_succ, sum_range_one]
    simp
  have hK : K = ∑ _i : Fin K, (1:ℕ) := by simp
  conv_rhs => lhs; rw [hK]
  unfold treeWeight sideSet
  rw [card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : a [] i = b
  · simp [leafWeight, move, h, h1]
  · simp [leafWeight, move, h, volume_zero]

theorem first_weight {m : Rule} (hw : Can m L (n+1) K 1) :
    K + n * ((K+1)/2) ≤ L * 2^n := by
  obtain ⟨_,a,_,w⟩ := hw
  have bounds (b : Bool) := winner_weight (winner_after w b)
  have total := split_total (fun _ => 0) a 0
  rw [cdf_zero] at total
  dsimp only at total
  obtain ⟨b,hb⟩ : ∃ b, (K+1)/2 ≤ (sideSet (fun _ => 0) a b 0).card := by
    by_cases big : (K+1)/2 ≤ (sideSet (fun _ => 0) a true 0).card
    · exact ⟨true, big⟩
    · exact ⟨false, by omega⟩
  have h := bounds b
  rw [one_weight] at h
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left n hb) K).trans h

def upper (L n E : ℕ) : ℕ :=
  let u := (L * 2^n) / volume n E
  if E = 1 ∧ n ≠ 0 ∧ L * 2^(n-1) < u + (n-1) * ((u+1)/2) then u-1 else u

theorem upper_bound {m : Rule} (hw : Can m L n K E) : K ≤ upper L n E := by
  have h := (Nat.le_div_iff_mul_le (volume_pos n E)).mpr (can_volume hw)
  unfold upper
  dsimp only
  split
  next bad =>
    obtain ⟨rfl,hpos,bad⟩ := bad
    cases n with
    | zero => contradiction
    | succ n =>
      refine Nat.le_sub_one_of_lt (lt_of_le_of_ne h ?_)
      intro eq
      rw [← eq] at bad
      exact (first_weight hw).not_gt bad
  next => exact h

def swCheck (L E : ℕ) : ℕ → (ℕ → ℕ) → Bool
  | 0, p => decide (p E ≤ L)
  | q+1, p => swCheck L E q (rankStep p false) && swCheck L E q (rankStep p true)

theorem check_iff {p : ℕ → ℕ} :
    swCheck L E n p = true ↔
      ∀ w : List Bool, w.length = n → w.foldl rankStep p E ≤ L := by
  induction n generalizing p with
  | zero =>
    constructor
    · intro h w hw
      rw [List.eq_nil_of_length_eq_zero hw]
      exact of_decide_eq_true h
    · intro h
      exact decide_eq_true (h [] rfl)
  | succ n ih =>
    rw [swCheck, Bool.and_eq_true, ih, ih]
    constructor
    · intro h w hw
      cases w with
      | nil => simp at hw
      | cons b w =>
        cases b with
        | false => exact h.1 w (Nat.succ.inj hw)
        | true => exact h.2 w (Nat.succ.inj hw)
    · intro h
      exact ⟨fun v hv => h (false :: v) (by simp [hv]),
        fun v hv => h (true :: v) (by simp [hv])⟩

theorem can_check : Can sw L n K E ↔ 0 < K ∧ swCheck L E n (fun _ => K) = true := by
  rw [can_sw_iff, check_iff]
  rfl

def shorterCheck (L n : ℕ) : Bool :=
  (List.range n).all fun t =>
    (List.range t).all fun e =>
      let k := upper L t e
      decide (e = 0 ∨ k ≤ L) || swCheck L e t (fun _ => k)

theorem can_few (pos : 0 < K) (le : K ≤ L) : Can sw L n K E :=
  (can_sw_iff _ _ _ _).mpr ⟨pos, fun w _ => (rankRun_le _ w E).trans le⟩

theorem equivalent_before (h : shorterCheck L n = true) :
    ∀ t < n, ∀ e k, Can free L t k e ↔ Can sw L t k e := by
  intro t ht e k
  constructor
  · intro hfree
    have pos := hfree.1
    by_cases ez : e = 0
    · subst e
      have h' := can_volume hfree
      rw [volume_zero, mul_one] at h'
      exact (can_sw_zero _ _ _).mpr ⟨pos, h'⟩
    by_cases he : e < t
    · have chk := List.all_eq_true.mp (List.all_eq_true.mp h t (List.mem_range.mpr ht))
        e (List.mem_range.mpr he)
      simp only [Bool.or_eq_true, decide_eq_true_eq, ez, false_or] at chk
      have hu := upper_bound hfree
      rcases chk with small | good
      · exact can_few pos (hu.trans small)
      · exact can_sw_mono pos hu (can_check.mpr ⟨pos.trans_le hu,good⟩)
    · obtain ⟨_,a,_,win⟩ := hfree
      have few := winner_iff_cdf.mp win (List.replicate t true) (by simp)
      have eq : cdf (run a (fun _ => 0) (List.replicate t true)) e = k := by
        have all (j : Fin k) : run a (fun _ => 0) (List.replicate t true) j ≤ (e : ℤ) := by
          have b := run_bound a (fun _ => 0) (List.replicate t true) j
          simp only [List.length_replicate, zero_add] at b
          omega
        simp [cdf, all]
      exact can_few pos (eq ▸ few)
  · rintro ⟨pos,a,_,win⟩
    exact ⟨pos,a,by simp,win⟩

theorem top_sw (pos : 0 < K) (good : swCheck L 1 n (fun _ => K) = true)
    (bad : swCheck L 1 n (fun _ => K+1) = false) : Maximum sw L n 1 K := by
  refine ⟨can_check.mpr ⟨pos, good⟩, ?_⟩
  intro k hw
  by_contra! large
  have hb := (can_check.mp (can_sw_mono (show 0 < K+1 by omega) large hw)).2
  simp [bad] at hb

theorem top_free (good : Can free L n K 1) (bound : L * 2^n / volume n 1 ≤ K) :
    Maximum free L n 1 K := by
  refine ⟨good, fun k hk => ?_⟩
  exact ((Nat.le_div_iff_mul_le (volume_pos _ _)).mpr (can_volume hk)).trans bound

end FiniteRank
open FiniteRank

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem first_one : First 1 7 16 12 :=
  ⟨equivalent_before (by decide +kernel),
    top_free (free_of_check (by decide) (by decide +kernel)) (by decide +kernel),
    top_sw (by decide) (by decide +kernel) (by decide +kernel), by decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem first_two : First 2 5 10 8 :=
  ⟨equivalent_before (by decide +kernel),
    top_free (free_of_check (by decide) (by decide +kernel)) (by decide +kernel),
    top_sw (by decide) (by decide +kernel) (by decide +kernel), by decide⟩

set_option maxRecDepth 4000 in
theorem first_three : First 3 4 9 8 :=
  ⟨equivalent_before (by decide +kernel), top_free free_attained (by decide +kernel),
    top_sw (by decide) (by decide +kernel) (by decide +kernel), by decide⟩

theorem sw_attained : Can sw 3 2 9 0 := (can_sw_zero _ _ _).mpr (by decide)

end P004.Paper
