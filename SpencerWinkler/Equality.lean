/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Certificate

@[expose] public section

/-!
Strictness for list size at least three. A tight mean after removing the
first survivor would force identical demands. The next protected block
would violate the preceding layer's subset inequality.
-/
namespace P004

variable {α : Type*}

private theorem run_local (a : Strategy α) (x y : α → ℤ) (w : List Bool)
    (i : α) (same : x i = y i) : run a x w i = run a y w i := by
  induction w generalizing a x y with
  | nil => exact same
  | cons b w ih =>
    apply ih (after a b) (move a x b) (move a y b)
    simp only [move, same]

private theorem run_ge (a : Strategy α) (x : α → ℤ) (w : List Bool) (i : α) :
    x i ≤ run a x w i := by
  induction w generalizing a x with
  | nil => exact le_rfl
  | cons b w ih =>
    apply le_trans _ (ih (after a b) (move a x b))
    unfold move
    split <;> omega

/-- Replace one guaranteed survivor by a dead message at the lower quota. -/
theorem reserve {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    (win : Winner (L+1) q E a x) {j : α} (safe : x j ≤ E-q) :
    ∃ y : α → ℤ, Winner L q E a y ∧ ∀ i, i ≠ j → y i = x i := by
  classical
  let y := fun i => if i = j then E+1 else x i
  have eq : ∀ i, i ≠ j → y i = x i := by intro i hi; simp [y, hi]
  refine ⟨y, ?_, eq⟩
  rintro ⟨w, hw, W, card, pass⟩
  have nj : j ∉ W := by
    intro h
    have p := (run_ge a y w j).trans (pass j h)
    simp [y] at p
  apply win
  refine ⟨w, hw, insert j W, by rw [Finset.card_insert_of_notMem nj, card], ?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | h
  · have := run_bound a x w i
    omega
  · rw [← run_local a y x w i (eq i (fun e => nj (e ▸ h)))]
    exact pass i h

private theorem protected_block {r : ℕ} {B : Finset α} (a : Strategy α)
    (size : 2*r+2 ≤ B.card) :
    ∃ b : Bool, ∃ A ⊆ B, A.card = r+1 ∧ ∀ i ∈ A, a [] i = b := by
  have add := Finset.card_filter_add_card_filter_not (s := B) (fun i => a [] i = true)
  by_cases p : r+1 ≤ (B.filter (fun i => a [] i = true)).card
  · obtain ⟨A, sub, card⟩ := Finset.exists_subset_card_eq p
    exact ⟨true, A, fun _ hi => (Finset.mem_filter.mp (sub hi)).1, card,
      fun _ hi => (Finset.mem_filter.mp (sub hi)).2⟩
  · have n : r+1 ≤ (B.filter (fun i => ¬ a [] i = true)).card := by omega
    obtain ⟨A, sub, card⟩ := Finset.exists_subset_card_eq n
    refine ⟨false, A, fun _ hi => (Finset.mem_filter.mp (sub hi)).1, card, ?_⟩
    intro i hi
    have := (Finset.mem_filter.mp (sub hi)).2
    simpa using this

private theorem no_uniform {L q : ℕ} {E z : ℤ} {a : Strategy α} {x : α → ℤ}
    {B : Finset α} (big : 2 ≤ L) (win : Winner L q E a x)
    (size : 2*mass L+2 ≤ B.card) (uniform : ∀ i ∈ B, demand q E x i = z)
    (tight : (2*(mass L : ℤ)+1)*z = ((mass L : ℤ)+1)*((q : ℤ)+1)) : False := by
  classical
  have low := le_mass L
  have hp : 0 < z := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(mass L : ℤ)+1 by omega)
    rw [mul_zero, tight]
    exact mul_pos (by omega) (by omega)
  cases q with
  | zero =>
    have b := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega)
      (show 0 ≤ 2*(mass L : ℤ)+1 by omega)
    simp only [Nat.cast_zero, zero_add, mul_one] at tight
    omega
  | succ q =>
    obtain ⟨b, A, sub, card, safe⟩ := protected_block a size
    obtain ⟨j, hj, nj⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show A.card < B.card by omega)
    have step : ∀ i ∈ B, demand q E (move a x b) i =
        z-1 + (if a [] i = b then 0 else 1) := by
      intro i hi
      have h := uniform i hi
      unfold demand at *
      unfold move
      split <;> omega
    have lb : ∀ i ∈ insert j A, z-1 ≤ demand q E (move a x b) i := by
      intro i hi
      rw [step i (Finset.insert_subset_iff.mpr ⟨hj, sub⟩ hi)]
      split <;> omega
    have sum : (∑ i ∈ insert j A, demand q E (move a x b) i) ≤
        ((mass L : ℤ)+2)*(z-1)+1 := by
      have f : ∀ i ∈ A, demand q E (move a x b) i = z-1 := by
        intro i hi
        rw [step i (sub hi), safe i hi]
        simp
      rw [Finset.sum_insert nj, Finset.sum_eq_card_nsmul f, nsmul_eq_mul, card, Nat.cast_succ, step j hj]
      split <;> linarith
    have room := winner_demand (h := mass L+1) (winner_after win b)
      (by rw [Finset.card_insert_of_notMem nj, card]) (by omega) (by omega)
      (mass_even_next (by omega)) lb
    rw [Nat.cast_succ] at tight room
    have pos := mul_pos (show 0 < (mass L : ℤ) by omega) (show 0 < (mass L : ℤ)-1 by omega)
    linarith only [room, mul_le_mul_of_nonneg_left sum (show 0 ≤ 2*(mass L : ℤ) by omega),
      congrArg (fun v : ℤ => ((mass L : ℤ)+1)*v) tight, pos]

/-- Strict for every subset larger than the basic 2m+1 block. -/
theorem strict_mean {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    {B : Finset α} (big : 2 ≤ L) (win : Winner L q E a x)
    (size : 2*mass L+2 ≤ B.card) :
    (B.card : ℤ)*(((mass L : ℤ)+1)*((q : ℤ)+1)) <
      (2*(mass L : ℤ)+1)*(∑ i ∈ B, demand q E x i) := by
  classical
  apply lt_of_not_ge
  intro bad
  obtain ⟨j, hj, mx⟩ := B.exists_max_image (demand q E x) (Finset.card_pos.mp (by omega))
  obtain ⟨C, _, hc, avg⟩ := small_block (m := 2*mass L+1) (demand q E x) (B.erase j)
    (Finset.card_erase_of_mem hj) (by omega)
  have bound := full_demand win hc
  rw [Finset.sum_erase_eq_sub hj, Int.ofNat_sub (by omega : 1 ≤ B.card)] at avg
  push_cast at avg
  have a := (mul_le_mul_of_nonneg_left bound (show 0 ≤ (B.card : ℤ)-1 by omega)).trans avg
  have maxBound : (∑ i ∈ B, demand q E x i) ≤ (B.card : ℤ)*demand q E x j := by
    simpa using B.sum_le_card_nsmul (demand q E x) (demand q E x j) mx
  have pos : 0 < 2*(mass L : ℤ)+1 := by omega
  have tight : (2*(mass L : ℤ)+1)*demand q E x j = ((mass L : ℤ)+1)*((q : ℤ)+1) := by
    apply le_antisymm
    · linarith only [a, bad]
    · apply le_of_mul_le_mul_left _ (show 0 < (B.card : ℤ)-1 by omega)
      linarith only [a, mul_le_mul_of_nonneg_left maxBound pos.le]
  apply no_uniform big win size _ tight
  intro i hi
  apply le_antisymm (mx i hi)
  apply le_of_not_gt
  intro small
  have gap : (∑ u ∈ B, demand q E x u) < (B.card : ℤ)*demand q E x j := by
    have g : (∑ u ∈ B, demand q E x u) < (∑ _u ∈ B, demand q E x j) :=
      Finset.sum_lt_sum mx ⟨i, hi, small⟩
    simpa using g
  linarith only [a, mul_lt_mul_of_pos_left gap pos,
    congrArg (fun v : ℤ => ((B.card : ℤ)-1)*v) tight]

private theorem strict_stop {L q h : ℕ} {E t : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (big : 3 ≤ L) (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L < h)
    (fl : ∀ i ∈ C, E - q ≤ x i) {j : α} (hj : j ∈ C) (hjx : x j = E-q) :
    0 < room (mass L) h (E-q) t (mass L*(t+q) - (2*(mass L : ℤ)+1)*E) (∑ i ∈ C, x i) := by
  classical
  cases L with
  | zero => omega
  | succ L =>
    obtain ⟨y, next, eq⟩ := reserve win hjx.le
    have er : (C.erase j).card = h := by rw [Finset.card_erase_of_mem hj, hc]; omega
    rw [mass_succ] at hm
    have cut := strict_mean (B := C.erase j) (by omega : 2 ≤ L) next (by omega)
    have sum : (∑ i ∈ C.erase j, demand q E y i) =
        (∑ i ∈ C, x i) - (E-q) + (h : ℤ)*((q : ℤ)-E) := by
      calc
        _ = ∑ i ∈ C.erase j, (x i + ((q : ℤ)-E)) := by
          apply Finset.sum_congr rfl
          intro i hi
          obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
          have := fl i mem
          unfold demand
          rw [eq i ne]
          omega
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_erase_eq_sub hj, hjx, Finset.sum_const, er, nsmul_eq_mul]
    rw [er, sum] at cut
    rw [mass_succ]
    unfold room
    push_cast
    linarith only [cut]

/-- No equality at any state covered by the finite subset bound when L≥3. -/
theorem strict_room {L q h : ℕ} {E D : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (big : 3 ≤ L) (t : ℤ) (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L < h) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (fl : ∀ i ∈ C, E - q ≤ x i) (lb : ∀ i ∈ C, D ≤ x i) :
    0 < room (mass L) h D t (mass L*(t+q) - (2*(mass L : ℤ)+1)*E) (∑ i ∈ C, x i) := by
  have low := le_mass L
  have pos := mul_pos (show 0 < (h : ℤ) by omega) (show 0 < (mass L : ℤ) by omega)
  apply Int.add_one_le_iff.mp
  apply propagate t win hc h2 ev fl lb (by omega)
  intro t q a x j w f hj he
  exact Int.add_one_le_iff.mpr (strict_stop big w hc hm f hj he)

theorem strict_demand {L q h : ℕ} {E u : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (big : 3 ≤ L) (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L < h) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (lb : ∀ i ∈ C, u ≤ demand q E x i) :
    (2*(mass L : ℤ)-h)*u + (h : ℤ)*((mass L : ℤ)+1)*((q : ℤ)+1) <
      2*(mass L : ℤ)*(∑ i ∈ C, demand q E x i) := by
  let y (i : α) := demand q E x i + (E-q)
  have w : Winner L q E a y := winner_mono win (by intro i; unfold y demand; omega)
  have hy : ∀ i ∈ C, E-q ≤ y i := by
    intro i _
    unfold y demand
    omega
  have low : ∀ i ∈ C, u+(E-q) ≤ y i := fun i hi => by unfold y; have := lb i hi; omega
  have bound := strict_room big 0 w hc hm h2 ev hy low
  have eq : (∑ i ∈ C, y i) = (∑ i ∈ C, demand q E x i) + ((h : ℤ)+1)*(E-q) := by
    unfold y
    rw [Finset.sum_add_distrib]
    simp [hc, mul_sub]
  rw [eq] at bound
  unfold room at bound
  linarith only [bound]

/-- Initial finite gap for all adaptive binary strategies of list size L≥3. -/
theorem initial_strict_gap {n L : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (big : 3 ≤ L) (card : mass L+2 ≤ K.card) (win : Winner L n E a (fun _ => 0)) :
    (mass L : ℤ)+2 ≤ (mass L : ℤ)*n - (2*(mass L : ℤ)+1)*E := by
  have low := le_mass L
  have en := winner_budget (K := K) (by omega) win
  obtain ⟨C, _, hc⟩ := Finset.exists_subset_card_eq card
  have p := strict_room (D := 0) (h := mass L+1) big 0 win hc (by omega) (by omega)
    (mass_even_next (by omega)) (fun _ _ => by omega) (fun _ _ => le_rfl)
  unfold room at p
  simp only [Nat.cast_succ, zero_add, mul_zero, Finset.sum_const_zero, sub_zero] at p
  have gap := pos_of_mul_pos_right p (by omega)
  omega

theorem list_three {n : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (card : 9 ≤ K.card) (win : Winner 3 n E a (fun _ => 0)) :
    15*E + 9 ≤ 7*(n : ℤ) := by
  have g := initial_strict_gap (by decide : 3 ≤ 3) (K := K) (by exact card) win
  rw [show mass 3 = 7 by decide] at g
  omega

/-- The finite prefix inequality in Theorem 4, with denominators cleared.
    It suffices to choose any H+1 labels and a least-demand label j among them. -/
theorem theorem4_prefix {q L : ℕ} {E : ℤ} {a : Strategy α} {j : α} {B : Finset α}
    (pos : 0 < L) (w : List Bool) (win : Winner L (q+w.length) E a (fun _ => 0))
    (size : B.card = mass L+1) (nj : j ∉ B)
    (min : ∀ i ∈ B, demand q E (run a (fun _ => 0) w) j ≤ demand q E (run a (fun _ => 0) w) i) :
    let d := demand q E (run a (fun _ => 0) w)
    let H := (mass L : ℤ)+1
    H*H*((q : ℤ)+1) ≤ H*d j + 2*(mass L : ℤ)*(∑ i ∈ B, d i) ∧
    (3 ≤ L → H*H*((q : ℤ)+1) < H*d j + 2*(mass L : ℤ)*(∑ i ∈ B, d i)) := by
  classical
  let d := demand q E (run a (fun _ => 0) w)
  have low := le_mass L
  have next := winner_prefix w win
  have card : (insert j B).card = mass L+1+1 := by rw [Finset.card_insert_of_notMem nj, size]
  have lb : ∀ i ∈ insert j B, d j ≤ d i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact le_rfl
    · exact min i h
  dsimp only
  constructor
  · have b := winner_demand next card (by omega) (by omega) (mass_even_next pos) lb
    rw [Finset.sum_insert nj, Nat.cast_succ] at b
    unfold d at b
    linarith only [b]
  · intro big
    have b := strict_demand big next card (by omega) (by omega) (mass_even_next pos) lb
    rw [Finset.sum_insert nj, Nat.cast_succ] at b
    unfold d at b
    linarith only [b]

end P004
