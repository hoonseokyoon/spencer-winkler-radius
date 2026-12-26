/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
A finite binary feedback game. A strategy maps the already received word to
one bit for every candidate. Error counts may start at any integer.
-/
namespace P004

variable {α : Type*}

abbrev Strategy (α : Type*) := List Bool → α → Bool

def after (a : Strategy α) (b : Bool) : Strategy α :=
  fun w => a (b :: w)

def move (a : Strategy α) (x : α → ℤ) (b : Bool) (i : α) : ℤ :=
  x i + if a [] i = b then 0 else 1

def run (a : Strategy α) (x : α → ℤ) : List Bool → α → ℤ
  | [] => x
  | b :: w => run (after a b) (move a x b) w

def mass (L : ℕ) := 2^L-1

theorem mass_succ (L : ℕ) : mass (L+1) = 2*mass L+1 := by
  have := Nat.one_le_pow L 2 (by decide)
  unfold mass
  rw [pow_succ]
  omega

theorem run_bound (a : Strategy α) (x : α → ℤ) (w : List Bool) (i : α) :
    run a x w i ≤ x i + w.length := by
  induction w generalizing a x with
  | nil => simp [run]
  | cons b w ih =>
    rw [run, List.length_cons, Nat.cast_succ]
    apply le_trans (ih (after a b) (move a x b))
    unfold move
    split <;> omega

theorem minority (a : Strategy α) (x : α → ℤ) (C : Finset α) (r : ℕ)
    (hc : C.card = 2*r+1) :
    ∃ b : Bool, ∑ i ∈ C, move a x b i ≤ (∑ i ∈ C, x i) + r := by
  have eq : (∑ i ∈ C, move a x false i) + (∑ i ∈ C, move a x true i) =
      (∑ i ∈ C, x i) + (∑ i ∈ C, x i) + C.card := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      show (C.card : ℤ) = ∑ _i ∈ C, (1 : ℤ) by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : a [] i <;> simp [move, h] <;> ring
  by_cases p : ∑ i ∈ C, move a x false i ≤ (∑ i ∈ C, x i) + r
  · exact ⟨false, p⟩
  · exact ⟨true, by omega⟩

theorem halve (C : Finset α) (x : α → ℤ) (r : ℕ) (hc : C.card = 2*r) :
    ∃ B ⊆ C, B.card = r ∧ 2*(∑ i ∈ B, x i) ≤ ∑ i ∈ C, x i := by
  classical
  obtain ⟨B, hb, hcard⟩ := Finset.exists_subset_card_eq (show r ≤ C.card by omega)
  by_cases p : 2*(∑ i ∈ B, x i) ≤ ∑ i ∈ C, x i
  · exact ⟨B, hb, hcard, p⟩
  · refine ⟨C \ B, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hb]
      omega
    · have := Finset.sum_sdiff (f := x) hb
      omega

/-- A witness consists of one received word and distinct labels all below
    the inclusive error budget. -/
def Survives (L q : ℕ) (E : ℤ) (a : Strategy α) (x : α → ℤ) (C : Finset α) : Prop :=
  ∃ w : List Bool, w.length = q ∧
    ∃ W ⊆ C, W.card = L ∧ ∀ i ∈ W, run a x w i ≤ E

theorem keep_safe {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} {j : α} (hj : j ∉ C) (safe : x j ≤ E - q)
    (s : Survives L q E a x C) :
    ∃ w : List Bool, w.length = q ∧
      ∃ W : Finset α, W.card = L+1 ∧
        (∀ i ∈ W, i = j ∨ i ∈ C) ∧ ∀ i ∈ W, run a x w i ≤ E := by
  classical
  obtain ⟨w, hw, W, sub, card, hu⟩ := s
  refine ⟨w, hw, insert j W, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hj (sub h)), card]
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (sub h)
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · have := run_bound a x w i
      omega
    · exact hu i h

private theorem survival_aux (fuel : ℕ) {L q : ℕ} {E : ℤ}
    (a : Strategy α) (x : α → ℤ) (C : Finset α) (hf : L+q ≤ fuel)
    (hc : C.card = mass L) (floor : ∀ i ∈ C, E - q ≤ x i)
    (budget : 2*(∑ i ∈ C, x i) < 2*(C.card : ℤ)*E - ((C.card : ℤ)-1)*q + ((C.card : ℤ)+1)) :
    Survives L q E a x C := by
  classical
  induction fuel generalizing L q a x C with
  | zero =>
    have : L = 0 := by omega
    exact ⟨List.replicate q false, by simp, ∅, Finset.empty_subset _, by simp [this], by simp⟩
  | succ fuel ih =>
    cases L with
    | zero =>
      exact ⟨List.replicate q false, by simp, ∅, Finset.empty_subset _, by simp, by simp⟩
    | succ L =>
      rw [mass_succ] at hc
      have cc : (C.card : ℤ) = 2*(mass L : ℤ)+1 := by omega
      by_cases safe : ∃ j ∈ C, x j = E-q
      · obtain ⟨j, hj, hjx⟩ := safe
        have er : (C.erase j).card = 2*mass L := by rw [Finset.card_erase_of_mem hj]; omega
        obtain ⟨B, sub, hB, hb⟩ := halve (C.erase j) x (mass L) er
        have be : 2*(∑ i ∈ B, x i) < 2*(B.card : ℤ)*E - ((B.card : ℤ)-1)*q + ((B.card : ℤ)+1) := by
          rw [Finset.sum_erase_eq_sub hj, hjx] at hb
          rw [cc] at budget
          rw [hB]
          linarith only [hb, budget]
        have cert := ih (L := L) (q := q) a x B (by omega) hB
          (fun i hi => floor i (Finset.mem_erase.mp (sub hi)).2) be
        have nj : j ∉ B := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
        obtain ⟨w, hw, W, card, belong, pass⟩ := keep_safe nj hjx.le cert
        refine ⟨w, hw, W, ?_, card, pass⟩
        intro i hi
        rcases belong i hi with rfl | h
        · exact hj
        · exact (Finset.mem_erase.mp (sub h)).2
      · have strict : ∀ i ∈ C, E-q < x i := by
          intro i hi
          have ne : x i ≠ E-q := fun h => safe ⟨i, hi, h⟩
          have := floor i hi
          omega
        cases q with
        | zero =>
          have hh : (C.card : ℤ)*(E+1) ≤ ∑ i ∈ C, x i := by
            have p : (∑ _i ∈ C, (E+1)) ≤ ∑ i ∈ C, x i :=
              Finset.sum_le_sum fun i hi => by have := strict i hi; omega
            simpa using p
          simp only [Nat.cast_zero, mul_zero, sub_zero] at budget
          linarith only [hh, budget, show 1 ≤ (C.card : ℤ) by omega]
        | succ q =>
          obtain ⟨b, hb⟩ := minority a x C (mass L) hc
          have fl : ∀ i ∈ C, E-q ≤ move a x b i := by
            intro i hi
            have p := strict i hi
            unfold move
            split <;> omega
          have be : 2*(∑ i ∈ C, move a x b i) < 2*(C.card : ℤ)*E - ((C.card : ℤ)-1)*q + ((C.card : ℤ)+1) := by
            rw [Nat.cast_succ] at budget
            linarith only [cc, hb, budget]
          obtain ⟨w, hw, cert⟩ := ih (L := L+1) (q := q) (after a b) (move a x b) C
            (by omega) (by rw [mass_succ, hc]) fl be
          exact ⟨b :: w, by simp [hw], cert⟩

/-- General recursive endgame criterion for all adaptive binary strategies. -/
theorem survival {L q : ℕ} {E : ℤ} (a : Strategy α) (x : α → ℤ) (C : Finset α)
    (hc : C.card = mass L) (floor : ∀ i ∈ C, E - q ≤ x i)
    (budget : 2*(∑ i ∈ C, x i) < 2*(C.card : ℤ)*E - ((C.card : ℤ)-1)*q + ((C.card : ℤ)+1)) :
    Survives L q E a x C :=
  survival_aux (L+q) a x C le_rfl hc floor budget

/-- No received word can leave L+1 distinct messages within budget. -/
def Winner (L q : ℕ) (E : ℤ) (a : Strategy α) (x : α → ℤ) : Prop :=
  ¬ ∃ w : List Bool, w.length = q ∧
    ∃ W : Finset α, W.card = L+1 ∧ ∀ i ∈ W, run a x w i ≤ E

theorem winner_after {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    (win : Winner L (q+1) E a x) (b : Bool) :
    Winner L q E (after a b) (move a x b) := by
  rintro ⟨w, hw, W, card, cert⟩
  exact win ⟨b :: w, by simp [hw], W, card, cert⟩

theorem strict_cutoff {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} {j : α} (win : Winner L q E a x)
    (hj : j ∉ C) (safe : x j ≤ E - q) (hc : C.card = mass L)
    (floor : ∀ i ∈ C, E - q ≤ x i) :
    2*(C.card : ℤ)*E - ((C.card : ℤ)-1)*q + ((C.card : ℤ)+1) ≤ 2*(∑ i ∈ C, x i) := by
  apply le_of_not_gt
  intro budget
  obtain ⟨w, hw, W, card, _, pass⟩ := keep_safe hj safe (survival a x C hc floor budget)
  exact win ⟨w, hw, W, card, pass⟩

/-- Apply the same certificate directly to 2m+1 candidates at an arbitrary
    state before the first automatic survivor. -/
theorem full_cutoff {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (win : Winner L q E a x)
    (hc : C.card = 2*mass L+1) (floor : ∀ i ∈ C, E - q ≤ x i) :
    (2*(mass L : ℤ)+1)*E + ((mass L : ℤ)+1) ≤
      (∑ i ∈ C, x i) + (mass L : ℤ)*q := by
  apply le_of_not_gt
  intro bad
  have cc : (C.card : ℤ) = 2*(mass L : ℤ)+1 := by omega
  obtain ⟨w, hw, W, _, card, pass⟩ := survival (L := L+1) a x C
    (by rw [mass_succ, hc]) floor (by rw [cc]; linarith only [bad])
  exact win ⟨w, hw, W, card, pass⟩

end P004
