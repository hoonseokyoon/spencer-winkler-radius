/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Rigidity
public import SpencerWinkler.Survival
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
The game-level certificate. Every winning continuation satisfies the bound
on every subset of h+1 distinct messages. The proof fixes that subset while
choosing future answers, so it never needs a tie-breaking convention.
-/
namespace P004

variable {α : Type*}

/-- A subset of any prescribed size whose mean is at most the overall mean. -/
theorem small_block {m h : ℕ} (x : α → ℤ) (C : Finset α) (hc : C.card = h) (hm : m ≤ h) :
    ∃ B ⊆ C, B.card = m ∧ (h : ℤ)*(∑ i ∈ B, x i) ≤ (m : ℤ)*(∑ i ∈ C, x i) := by
  classical
  induction h, hm using Nat.le_induction generalizing C with
  | base => exact ⟨C, by exact fun _ hi => hi, hc, le_rfl⟩
  | succ h _ ih =>
    obtain ⟨j, hj, hmax⟩ := C.exists_max_image x (Finset.card_pos.mp (by omega))
    obtain ⟨B, sub, card, p⟩ := ih (C.erase j) (by rw [Finset.card_erase_of_mem hj, hc]; omega)
    have bc : B ⊆ C := fun _ hi => (Finset.mem_erase.mp (sub hi)).2
    have b : (∑ i ∈ B, x i) ≤ (m : ℤ)*x j := by
      have a := B.sum_le_card_nsmul x (x j) fun i hi => hmax i (bc hi)
      simpa [card] using a
    rw [Finset.sum_erase_eq_sub hj] at p
    refine ⟨B, bc, card, ?_⟩
    rw [Nat.cast_succ]
    linarith only [p,b]

private theorem stop_subset {L q h : ℕ} {E t : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L ≤ h)
    (fl : ∀ i ∈ C, E - q ≤ x i) {j : α} (hj : j ∈ C) (hjx : x j = E-q) :
    room (mass L) h (E-q) t (mass L*(t+q) - (2*(mass L : ℤ)+1)*E) (∑ i ∈ C, x i) ≥ 0 := by
  classical
  obtain ⟨B, sub, card, p⟩ := small_block x (C.erase j)
    (by rw [Finset.card_erase_of_mem hj, hc]; omega) hm
  have nj : j ∉ B := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
  have cut := strict_cutoff win nj hjx.le card (fun i hi => fl i (Finset.mem_erase.mp (sub hi)).2)
  rw [card] at cut
  rw [Finset.sum_erase_eq_sub hj, hjx] at p
  unfold room
  linarith only [p, mul_le_mul_of_nonneg_left cut (show 0 ≤ (h : ℤ) by omega)]

private theorem end_subset {h m : ℕ} {E D t : ℤ} {x : α → ℤ} {C : Finset α}
    (hc : C.card = h+1) (h2 : h ≤ 2*m) (fl : ∀ i ∈ C, E < x i) (lb : ∀ i ∈ C, D ≤ x i) :
    room m h D t (m*t - (2*(m : ℤ)+1)*E) (∑ i ∈ C, x i) ≥ (h : ℤ)*m := by
  let z := max D (E+1)
  have b : ((h : ℤ)+1)*z ≤ ∑ i ∈ C, x i := by
    have p : (∑ _i ∈ C, z) ≤ ∑ i ∈ C, x i := by
      apply Finset.sum_le_sum
      intro i hi
      exact max_le (lb i hi) (by have := fl i hi; omega)
    simpa [hc] using p
  have a := mul_le_mul_of_nonneg_left b (show 0 ≤ (m : ℤ) by omega)
  have d := mul_le_mul_of_nonneg_left (show D ≤ z from le_max_left _ _)
    (show 0 ≤ 2*(m : ℤ)-h by omega)
  have e := mul_le_mul_of_nonneg_left (show E+1 ≤ z from le_max_right _ _)
    (mul_nonneg (show 0 ≤ (h : ℤ) by omega) (show 0 ≤ 2*(m : ℤ)+1 by omega))
  unfold room
  linarith only [a, d, e]

/-- A terminal bound propagates backwards through majority protection
    of a fixed set. This includes the case of no safe candidate at time 0. -/
theorem propagate {L q h : ℕ} {E D gain : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (t : ℤ) (win : Winner L q E a x)
    (hc : C.card = h+1) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (fl : ∀ i ∈ C, E - q ≤ x i) (lb : ∀ i ∈ C, D ≤ x i)
    (small : gain ≤ (h : ℤ)*mass L)
    (stop : ∀ (t : ℤ) (q : ℕ) (a : Strategy α) (x : α → ℤ) (j : α),
      Winner L q E a x → (∀ i ∈ C, E-q ≤ x i) → j ∈ C → x j = E-q →
      gain ≤ room (mass L) h (E-q) t (mass L*(t+q) - (2*(mass L : ℤ)+1)*E) (∑ i ∈ C, x i)) :
    gain ≤ room (mass L) h D t (mass L*(t+q) - (2*(mass L : ℤ)+1)*E) (∑ i ∈ C, x i) := by
  induction q using Nat.strong_induction_on generalizing a x t with
  | h q ih =>
    by_cases safe : ∃ j ∈ C, x j = E-q
    · obtain ⟨j, hj, hjx⟩ := safe
      have p := stop t q a x j win fl hj hjx
      have b := mul_le_mul_of_nonneg_left ((lb j hj).trans hjx.le)
        (show 0 ≤ 2*(mass L : ℤ)-h by omega)
      unfold room at *
      linarith only [p, b]
    · have strict : ∀ i ∈ C, E-q < x i := by
        intro i hi
        have ne : x i ≠ E-q := fun he => safe ⟨i, hi, he⟩
        have := fl i hi
        omega
      cases q with
      | zero =>
        simp only [Nat.cast_zero, sub_zero, add_zero] at strict ⊢
        exact small.trans (end_subset hc h2 strict lb)
      | succ q =>
        obtain ⟨d, hd⟩ := ev
        obtain ⟨b, hb⟩ := minority a x C d (by omega)
        have inc : ∀ i : α, x i ≤ move a x b i := by
          intro i
          unfold move
          split <;> omega
        have next := ih q (by omega) (t+1) (winner_after win b)
          (fun i hi => by have := strict i hi; have := inc i; omega)
          (fun i hi => (lb i hi).trans (inc i))
        have gap : 2*((∑ i ∈ C, move a x b i)-(∑ i ∈ C, x i)) ≤ (h : ℤ) := by omega
        rw [Nat.cast_succ]
        unfold room at *
        linarith only [next, mul_le_mul_of_nonneg_left gap (show 0 ≤ (mass L : ℤ) by omega)]

/-- Finite rigidity at a winning state. D can be any common lower bound. -/
theorem winner_room {L q h : ℕ} {E D : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (t : ℤ) (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L ≤ h) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (fl : ∀ i ∈ C, E - q ≤ x i) (lb : ∀ i ∈ C, D ≤ x i) :
    0 ≤ room (mass L) h D t (mass L*(t+q) - (2*(mass L : ℤ)+1)*E) (∑ i ∈ C, x i) := by
  apply propagate t win hc h2 ev fl lb (mul_nonneg (by omega) (by omega))
  intro t q a x j w f hj he
  exact stop_subset w hc hm f hj he

/-- Continuation strategy after an arbitrary received prefix. -/
def follow (a : Strategy α) : List Bool → Strategy α
  | [] => a
  | b :: w => follow (after a b) w

theorem winner_prefix {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    (w : List Bool) (win : Winner L (q+w.length) E a x) :
    Winner L q E (follow a w) (run a x w) := by
  induction w generalizing x a with
  | nil => exact win
  | cons b w ih =>
    rw [List.length_cons, ← Nat.add_assoc] at win
    exact ih (winner_after win b)

/-- Increasing starting errors cannot introduce a violating word. -/
theorem winner_mono {L q : ℕ} {E : ℤ} {a : Strategy α} {x y : α → ℤ}
    (win : Winner L q E a x) (hxy : ∀ i, x i ≤ y i) :
    Winner L q E a y := by
  have run_le : ∀ (w : List Bool) (a : Strategy α) (x y : α → ℤ),
      (∀ i, x i ≤ y i) → ∀ i, run a x w i ≤ run a y w i := by
    intro w
    induction w with
    | nil => exact fun _ _ _ xy => xy
    | cons b w ih =>
      intro a x y xy
      exact ih (after a b) (move a x b) (move a y b) (fun i => add_le_add_left (xy i) _)
  rintro ⟨w, hw, W, card, pass⟩
  exact win ⟨w, hw, W, card, fun i hi => (run_le w a x y hxy i).trans (pass i hi)⟩

def demand (q : ℕ) (E : ℤ) (x : α → ℤ) (i : α) : ℤ :=
  max 0 ((q : ℤ)+x i-E)

/-- The clipped demand form applies also to already safe candidates.
    For h=2m and m>0 it gives Σd ≥ (m+1)(q+1). -/
theorem winner_demand {L q h : ℕ} {E u : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L ≤ h) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (lb : ∀ i ∈ C, u ≤ demand q E x i) :
    (2*(mass L : ℤ)-h)*u + (h : ℤ)*((mass L : ℤ)+1)*((q : ℤ)+1) ≤
      2*(mass L : ℤ)*(∑ i ∈ C, demand q E x i) := by
  let y (i : α) := demand q E x i + (E-q)
  have w : Winner L q E a y := winner_mono win (by intro i; unfold y demand; omega)
  have hy : ∀ i ∈ C, E-q ≤ y i := by
    intro i _
    unfold y demand
    omega
  have low : ∀ i ∈ C, u+(E-q) ≤ y i := fun i hi => by unfold y; have := lb i hi; omega
  have bound := winner_room 0 w hc hm h2 ev hy low
  have eq : (∑ i ∈ C, y i) = (∑ i ∈ C, demand q E x i) + ((h : ℤ)+1)*(E-q) := by
    unfold y
    rw [Finset.sum_add_distrib]
    simp [hc, mul_sub]
  rw [eq] at bound
  unfold room at bound
  linarith only [bound]

/-- Full subset inequality including L=0. -/
theorem full_demand {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (win : Winner L q E a x) (hc : C.card = 2*mass L+1) :
    ((mass L : ℤ)+1)*((q : ℤ)+1) ≤ ∑ i ∈ C, demand q E x i := by
  let y (i : α) := demand q E x i + (E-q)
  have w : Winner L q E a y := winner_mono win (by intro i; unfold y demand; omega)
  have hy : ∀ i ∈ C, E-q ≤ y i := by
    intro i _
    unfold y demand
    omega
  have bound := full_cutoff w hc hy
  have eq : (∑ i ∈ C, y i) = (∑ i ∈ C, demand q E x i) + (2*(mass L : ℤ)+1)*(E-q) := by
    unfold y
    rw [Finset.sum_add_distrib]
    simp [hc, mul_sub]
  rw [eq] at bound
  linarith only [bound]

theorem le_mass (L : ℕ) : L ≤ mass L := by
  induction L with
  | zero => omega
  | succ L ih => rw [mass_succ]; omega

theorem mass_even_next {L : ℕ} (pos : 0 < L) : ∃ d : ℕ, mass L + 1 = 2*d := by
  cases L with
  | zero => omega
  | succ L => exact ⟨mass L + 1, by rw [mass_succ]; omega⟩

theorem winner_budget {n L : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (card : L+1 ≤ K.card) (win : Winner L n E a (fun _ => 0)) : E < n := by
  apply lt_of_not_ge
  intro big
  obtain ⟨W, _, hw⟩ := Finset.exists_subset_card_eq card
  refine win ⟨List.replicate n false, by simp, W, hw, ?_⟩
  intro i _
  have hb := run_bound a (fun _ => 0) (List.replicate n false) i
  simpa using hb.trans (by simpa using big : (0 : ℤ)+(List.replicate n false).length ≤ E)

/-- From the original zero-error state, with no stopping or path assumptions. -/
theorem initial_gap {n L : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (pos : 0 < L) (card : mass L+2 ≤ K.card) (win : Winner L n E a (fun _ => 0)) :
    (mass L : ℤ)+1 ≤ (mass L : ℤ)*n - (2*(mass L : ℤ)+1)*E := by
  have low := le_mass L
  have en := winner_budget (K := K) (by omega) win
  obtain ⟨C, _, hc⟩ := Finset.exists_subset_card_eq card
  have p := winner_room (D := 0) (h := mass L+1) 0 win hc (by omega) (by omega) (mass_even_next pos)
    (fun _ _ => by omega) (fun _ _ => le_rfl)
  unfold room at p
  simp only [Nat.cast_succ, zero_add, mul_zero, Finset.sum_const_zero, sub_zero] at p
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right p (by omega))

end P004
