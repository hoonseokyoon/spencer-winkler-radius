/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Volume

@[expose] public section

/-! An unrestricted suffix can be filled exactly if at most one message
    has any positive residual budget. Its two continuation weights fit
    in the two subtrees separately. Other live messages have weight one,
    so assigning a suitable subset to the left child completes the split. -/
namespace P004.Paper
open Finset Rule

variable {L K n t E : ℕ} {q : ℤ}

def spare (q : ℤ) (x : Fin K → ℤ) : Finset (Fin K) :=
  univ.filter fun i => x i < q

def tight (q : ℤ) (x : Fin K → ℤ) : Finset (Fin K) :=
  univ.filter fun i => x i = q

def reserved (n : ℕ) (q : ℤ) (x : Fin K → ℤ) (d : ℤ) : ℕ :=
  ∑ i ∈ spare q x, leafWeight n q (x i + d)

theorem reserved_le {x : Fin K → ℤ} (n : ℕ) (d : ℤ)
    (hs : (spare q x).card ≤ 1) : reserved n q x d ≤ 2^n := by
  unfold reserved
  calc
    _ ≤ (spare q x).card • (2^n : ℕ) := sum_le_card_nsmul _ _ _ (by
      intro i _
      unfold leafWeight
      split
      · exact volume_le_all _ _
      · exact Nat.zero_le _)
    _ ≤ 2^n := by simpa using Nat.mul_le_mul_right (2^n) hs

theorem tree_weight_decompose (n : ℕ) (q : ℤ) (x : Fin K → ℤ) :
    treeWeight n q x = reserved n q x 0 + (tight q x).card := by
  unfold treeWeight reserved spare tight
  rw [sum_filter, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (x i) q with lt|eq|gt
  · simp [lt, lt.ne]
  · simp [eq, leafWeight, volume_zero]
  · simp [gt.not_gt, gt.ne', leafWeight, gt.not_ge]

theorem tree_weight_decompose_succ (n : ℕ) (q : ℤ) (x : Fin K → ℤ) :
    treeWeight (n+1) q x = reserved n q x 0 + reserved n q x 1 + (tight q x).card := by
  rw [tree_weight_decompose]
  unfold reserved
  simp only [add_zero, leaf_weight_step, sum_add_distrib]

theorem spare_move (a : Strategy (Fin K)) (x : Fin K → ℤ) (b : Bool) :
    spare q (move a x b) ⊆ spare q x := by
  intro i hi
  simp only [spare, mem_filter, mem_univ, true_and] at hi ⊢
  unfold move at hi
  split at hi <;> omega

def splitExact (q : ℤ) (x : Fin K → ℤ) (S : Finset (Fin K)) : Strategy (Fin K) :=
  fun _ i => if x i < q ∨ i ∈ S then false else true

theorem split_exact_weight (n : ℕ) (x : Fin K → ℤ) {S : Finset (Fin K)}
    (sub : S ⊆ tight q x) :
    treeWeight n q (move (splitExact q x S) x false) = reserved n q x 0 + S.card := by
  unfold treeWeight reserved spare
  rw [sum_filter, show S.card = ∑ i : Fin K, if i ∈ S then 1 else 0 by simp, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · have eq := (mem_filter.mp (sub hi)).2
    simp [move, splitExact, hi, eq, leafWeight, volume_zero]
  · by_cases hi' : x i < q
    · simp [move, splitExact, hi, hi']
    · simp [move, splitExact, hi, hi', leafWeight, show ¬x i + 1 ≤ q by omega]

theorem split_fits {x : Fin K → ℤ} (hl : 1 ≤ L)
    (hs : (spare q x).card ≤ 1) (hw : treeWeight (n+1) q x ≤ L * 2^(n+1)) :
    ∃ a : Strategy (Fin K), ∀ b, treeWeight n q (move a x b) ≤ L * 2^n := by
  have u := (reserved_le n 0 hs).trans (Nat.le_mul_of_pos_left (2^n) hl)
  have v := (reserved_le n 1 hs).trans (Nat.le_mul_of_pos_left (2^n) hl)
  rw [pow_succ, ← mul_assoc] at hw
  have full := tree_weight_decompose_succ n q x
  let s := min (L * 2^n - reserved n q x 0) (tight q x).card
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show s ≤ (tight q x).card from min_le_right _ _)
  have left := split_exact_weight n x sub
  have sum := tree_weight_step n q x (splitExact q x S)
  refine ⟨splitExact q x S, ?_⟩
  intro b
  dsimp [s] at card
  cases b <;> omega

/-- Join arbitrary winning continuation strategies after a given first split. -/
theorem join_winners (x : Fin K → ℤ) (a : Strategy (Fin K))
    (h : ∀ b, ∃ v, Winner L n q v (move a x b)) :
    ∃ v, Winner L (n+1) q v x := by
  choose v hv using h
  let c : Strategy (Fin K) := fun w => match w with
    | [] => a []
    | b :: tail => v b tail
  refine ⟨c, ?_⟩
  rintro ⟨w,hw,W,hW,hs⟩
  cases w with
  | nil => simp at hw
  | cons b w => exact hv b ⟨w, Nat.succ.inj hw, W, hW, hs⟩

/-- Exact volume suffices in every state with at most one non-tight survivor. -/
theorem winner_one_spare {x : Fin K → ℤ} (hl : 1 ≤ L)
    (hs : (spare q x).card ≤ 1) (hw : treeWeight n q x ≤ L * 2^n) :
    ∃ a, Winner L n q a x := by
  induction n generalizing x with
  | zero =>
    rw [tree_weight_zero, pow_zero, mul_one] at hw
    refine ⟨fun _ _ => false, ?_⟩
    rintro ⟨w,hw',W,hW,pass⟩
    have emp := List.eq_nil_of_length_eq_zero hw'
    subst w
    have sub : W ⊆ univ.filter (fun i => x i ≤ q) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, pass i hi⟩
    have := (card_le_card sub).trans hw
    omega
  | succ n ih =>
    obtain ⟨a,fit⟩ := split_fits hl hs hw
    exact join_winners x a fun b =>
      ih ((card_le_card (spare_move a x b)).trans hs) (fit b)

/-- Run a prefix strategy, then choose a continuation from the received prefix. -/
theorem free_prefix (x : Fin K → ℤ) (a : Strategy (Fin K))
    (h : ∀ w : List Bool, w.length = t → ∃ v, Winner L n q v (run a x w)) :
    ∃ v, Winner L (t+n) q v x := by
  induction t generalizing a x with
  | zero => rw [zero_add]; exact h [] rfl
  | succ t ih =>
    rw [Nat.succ_add]
    apply join_winners x a
    intro b
    exact ih (move a x b) (after a b) (fun w hw => h (b :: w) (by simp [hw]))

end P004.Paper
