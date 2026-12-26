/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Statement

@[expose] public section

/-!
The exact volume inequality for arbitrary adaptive binary strategies.
The weight of each message splits over the two possible next received bits.
No counting over strategies or choice of a canonical tie order is involved.
-/
namespace P004.Paper
open Finset Rule

theorem volume_zero (n : ℕ) : volume n 0 = 1 := by simp [volume]

theorem volume_nil (E : ℕ) : volume 0 E = 1 := by
  unfold volume
  rw [sum_range_succ']
  simp

theorem volume_pascal (n E : ℕ) :
    volume (n+1) (E+1) = volume n E + volume n (E+1) := by
  unfold volume
  rw [sum_range_succ', sum_range_succ' (Nat.choose n) (E+1)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, sum_add_distrib, add_assoc]

theorem volume_mono_E (n : ℕ) {i j : ℕ} (h : i ≤ j) : volume n i ≤ volume n j :=
  sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))

theorem volume_mono_n (E : ℕ) {i j : ℕ} (h : i ≤ j) : volume i E ≤ volume j E :=
  sum_le_sum fun k _ => Nat.choose_le_choose k h

theorem volume_pos (n E : ℕ) : 0 < volume n E := by
  have h := volume_mono_E n (Nat.zero_le E)
  rwa [volume_zero] at h

theorem volume_le_all (n E : ℕ) : volume n E ≤ 2^n := by
  induction n generalizing E with
  | zero => simp [volume_nil]
  | succ n ih =>
    cases E with
    | zero => rw [volume_zero]; exact Nat.one_le_pow _ _ (by decide)
    | succ E => rw [volume_pascal, pow_succ]; have := ih E; have := ih (E+1); omega

def leafWeight (h : ℕ) (E x : ℤ) : ℕ := if x ≤ E then volume h (E-x).toNat else 0

theorem leaf_weight_step (n : ℕ) (E x : ℤ) :
    leafWeight (n+1) E x = leafWeight n E x + leafWeight n E (x+1) := by
  rcases lt_trichotomy x E with he|he|he
  · unfold leafWeight
    rw [ite_eq_left he.le, ite_eq_left he.le, ite_eq_left (by omega),
      show (E-x).toNat = (E-(x+1)).toNat + 1 by omega, volume_pascal, add_comm]
  · subst x
    simp [leafWeight, volume_zero]
  · simp [leafWeight, he.not_ge, show ¬ x+1 ≤ E by omega]

variable {K L n E : ℕ}

def treeWeight (n : ℕ) (E : ℤ) (x : Fin K → ℤ) :=
  ∑ i, leafWeight n E (x i)

theorem tree_weight_step (n : ℕ) (E : ℤ) (x : Fin K → ℤ) (a : Strategy (Fin K)) :
    treeWeight (n+1) E x =
    treeWeight n E (move a x false) + treeWeight n E (move a x true) := by
  unfold treeWeight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [leaf_weight_step]
  cases h : a [] i <;> simp [move, h, add_comm]

theorem tree_weight_zero (E : ℤ) (x : Fin K → ℤ) :
    treeWeight 0 E x = (univ.filter (fun i => x i ≤ E)).card := by
  simp [treeWeight, leafWeight, volume_nil]

theorem winner_weight {q : ℤ} {x : Fin K → ℤ} {a : Strategy (Fin K)}
    (win : Winner L n q a x) : treeWeight n q x ≤ L * 2^n := by
  induction n generalizing x a with
  | zero =>
    rw [tree_weight_zero, pow_zero, mul_one]
    by_contra! h
    obtain ⟨W,sub,card⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
    exact win ⟨[], rfl, W, card, fun i hi => (mem_filter.mp (sub hi)).2⟩
  | succ n ih =>
    rw [tree_weight_step n q x a, pow_succ, ← mul_assoc]
    have u := ih (winner_after win false)
    have v := ih (winner_after win true)
    omega

theorem can_volume {mode : Rule} (h : Can mode L n K E) : K * volume n E ≤ L * 2^n := by
  obtain ⟨_,a,_,win⟩ := h
  simpa [treeWeight, leafWeight] using winner_weight win

theorem can_one (m : Rule) (hl : 1 ≤ L) (n E : ℕ) : Can m L n 1 E := by
  refine ⟨by decide, fun _ _ => false, ?_, ?_⟩
  · intro _ w _
    refine ⟨Equiv.refl _, false, fun i j _ => ?_, fun i => ?_⟩
    · rw [Subsingleton.elim i j]
    · simp
  · rintro ⟨w,_,W,hw,_⟩
    have h := W.card_le_univ
    simp only [Fintype.card_fin] at h
    omega

theorem maximum_exists (m : Rule) (hl : 1 ≤ L) (n E : ℕ) :
    ∃ k, Maximum m L n E k := by
  classical
  let P := fun k => Can m L n k E
  have bound (k : ℕ) (hk : P k) : k ≤ L * 2^n :=
    (Nat.le_mul_of_pos_right k (volume_pos n E)).trans (can_volume hk)
  have u : P 1 := can_one m hl n E
  refine ⟨Nat.findGreatest P (L * 2^n), Nat.findGreatest_spec (bound 1 u) u, ?_⟩
  intro k hk
  exact le_of_not_gt fun hh => Nat.findGreatest_is_greatest hh (bound k hk) hk

end P004.Paper
