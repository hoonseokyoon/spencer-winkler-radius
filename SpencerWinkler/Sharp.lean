/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Equality

@[expose] public section

/-! Two different replies, two different candidate subsets. -/
namespace P004

variable {α : Type*}

theorem mass_twice (L : ℕ) : 2*L ≤ mass L + 1 := by
  induction L with
  | zero => omega
  | succ L ih => rw [mass_succ]; have := le_mass L; omega

private theorem zeros_bound {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    (win : Winner L q E a x) (C : Finset α) :
    (C.filter (fun i => demand q E x i = 0)).card ≤ L := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨W, sub, card⟩ := Finset.exists_subset_card_eq (show L+1 ≤ _ from bad)
  refine win ⟨List.replicate q false, by simp, W, card, ?_⟩
  intro i hi
  have z := (Finset.mem_filter.mp (sub hi)).2
  have h := run_bound a x (List.replicate q false) i
  rw [List.length_replicate] at h
  unfold demand at z
  omega

private def rest (a : Strategy α) (d : α → ℤ) (b : Bool) (i : α) : ℤ :=
  if a [] i = b then max 0 (d i - 1) else 0

private def group (a : Strategy α) (d : α → ℤ) (b : Bool) (C : Finset α) :=
  C.filter fun i => 0 < d i ∧ a [] i = b

private theorem step_total {q : ℕ} {E : ℤ} (a : Strategy α) (x : α → ℤ)
    (b : Bool) (C : Finset α) :
    (∑ i ∈ C, demand q E (move a x b) i) +
      ((group a (demand (q+1) E x) b C).card : ℤ) =
    ∑ i ∈ C, demand (q+1) E x i := by
  unfold group
  rw [Finset.natCast_card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold demand move
  by_cases h : a [] i = b <;> simp [h] <;> omega

private theorem pair_account (a : Strategy α) (d : α → ℤ) (C : Finset α)
    (nn : ∀ i, 0 ≤ d i) :
    let z := ((C.filter (fun i => d i = 0)).card : ℤ)
    ((group a d false C).card : ℤ) + (group a d true C).card + z = C.card ∧
    (∑ i ∈ C, rest a d false i) + (∑ i ∈ C, rest a d true i) + C.card =
      (∑ i ∈ C, d i) + z := by
  dsimp only
  unfold group
  have one : (C.card : ℤ) = ∑ _i ∈ C, (1 : ℤ) := by simp
  constructor
  · rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.natCast_card_filter,
      one, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := nn i
    cases h : a [] i <;> simp <;> split_ifs <;> omega
  · rw [Finset.natCast_card_filter, one, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := nn i
    cases h : a [] i <;> simp [rest, h] <;> split_ifs <;> omega

private theorem reply_subset {q r : ℕ} {E : ℤ} (a : Strategy α) (x : α → ℤ)
    {C : Finset α} (size : C.card = 2*r+1) {j : α} (hj : j ∈ C)
    (zero : demand (q+1) E x j = 0) (y : α → ℤ) (same : ∀ i, i ≠ j → y i = x i)
    (b : Bool) (few : (group a (demand (q+1) E x) (!b) C).card ≤ r) :
    ∃ B : Finset α, B.card = r ∧
      (∑ i ∈ B, demand q E (move a y b) i) ≤ ∑ i ∈ C, rest a (demand (q+1) E x) b i := by
  classical
  let P := group a (demand (q+1) E x) (!b) C
  have cnt := Finset.card_sdiff_of_subset (show P ⊆ C from Finset.filter_subset _ _)
  have jp : j ∈ C \ P := Finset.mem_sdiff.mpr ⟨hj, by
    intro h; have := (Finset.mem_filter.mp h).2.1; omega⟩
  have er := Finset.card_erase_of_mem jp
  change P.card ≤ r at few
  obtain ⟨B, sub, card⟩ := Finset.exists_subset_card_eq
    (show r ≤ ((C \ P).erase j).card by omega)
  refine ⟨B, card, ?_⟩
  have bc : B ⊆ C := fun _ hi => (Finset.mem_sdiff.mp (Finset.mem_erase.mp (sub hi)).2).1
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := rest a (demand (q+1) E x) b)
      bc (by intro i _ _; unfold rest; split <;> omega))
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨ne, h⟩ := Finset.mem_erase.mp (sub hi)
  obtain ⟨mem, np⟩ := Finset.mem_sdiff.mp h
  have opp : a [] i = (!b) → demand (q+1) E x i ≤ 0 := by
    intro eq
    exact le_of_not_gt (fun h => np (Finset.mem_filter.mpr ⟨mem, h, eq⟩))
  unfold rest demand move
  rw [same i ne]
  unfold demand at opp
  cases b <;> cases h : a [] i <;> simp [h] at opp ⊢ <;> omega

/-- The constant W-L is sharp when q=0. -/
theorem sharp_full {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (win : Winner L q E a x) (hc : C.card = 2*mass L+1) :
    ((mass L : ℤ)+1)*q + (2*(mass L : ℤ)+1) - L ≤ ∑ i ∈ C, demand q E x i := by
  induction q generalizing L a x C with
  | zero =>
    have z := zeros_bound win C
    have lo : (C.card : ℤ) ≤ (∑ i ∈ C, demand 0 E x i) +
        ((C.filter (fun i => demand 0 E x i = 0)).card : ℤ) := by
      rw [show (C.card : ℤ) = ∑ _i ∈ C, (1 : ℤ) by simp, Finset.natCast_card_filter,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      unfold demand
      split <;> omega
    simp only [Nat.cast_zero, mul_zero]
    omega
  | succ q ih =>
    cases L with
    | zero =>
      have h := full_demand win hc
      simpa [mass] using h
    | succ L =>
      let d := demand (q+1) E x
      have nn : ∀ i, 0 ≤ d i := by intro i; unfold d demand; omega
      by_cases many : ∃ b, mass (L+1) < (group a d b C).card
      · obtain ⟨b, hb⟩ := many
        have p := ih (winner_after win b) hc
        have e := step_total (q := q) (E := E) a x b C
        have f : (mass (L+1) : ℤ)+1 ≤ (group a (demand (q+1) E x) b C).card := by
          unfold d at hb
          omega
        rw [Nat.cast_succ q]
        linarith only [e, p, f]
      · have few : ∀ b, (group a d b C).card ≤ mass (L+1) :=
          fun b => Nat.le_of_not_gt (fun h => many ⟨b,h⟩)
        obtain ⟨count, total⟩ := pair_account a d C nn
        have f := few false
        have t := few true
        have zp : 0 < (C.filter (fun i => d i = 0)).card := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp zp
        obtain ⟨mem, zero⟩ := Finset.mem_filter.mp hj
        have jx : x j ≤ E-(q+1 : ℕ) := by unfold d demand at zero; omega
        obtain ⟨y, w, eq⟩ := reserve win jx
        have p : ∀ b, ((mass L : ℤ)+1)*q + (2*(mass L : ℤ)+1) - L ≤
            ∑ i ∈ C, rest a d b i := by
          intro b
          obtain ⟨B, card, e⟩ := reply_subset a x hc mem zero y eq b (few (!b))
          exact (ih (winner_after w b) (by rw [card, mass_succ])).trans e
        have cap : ((C.filter (fun i => d i = 0)).card : ℤ) ≤ (L : ℤ)+1 := by
          have z := zeros_bound win C
          unfold d
          omega
        have cc : (C.card : ℤ) = 2*(mass (L+1) : ℤ)+1 := by omega
        have low := mass_twice (L+1)
        have rem : 2*((L : ℤ)+1) ≤ (mass (L+1) : ℤ)+1 := by omega
        have massEq : (mass (L+1) : ℤ) = 2*(mass L : ℤ)+1 := by rw [mass_succ]; push_cast; rfl
        have p0 := p false
        have p1 := p true
        rw [massEq] at cc rem
        rw [massEq, Nat.cast_succ, Nat.cast_succ]
        change _ ≤ ∑ i ∈ C, d i
        linarith only [p0, p1, cap, total, cc, rem]


def sharpConstant (L : ℕ) : ℤ := 2*(mass L : ℤ)-2*L+2

private theorem sharp_room_aux {L q h : ℕ} {E D extra : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (t : ℤ) (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L < h) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (fl : ∀ i ∈ C, E - q ≤ x i) (lb : ∀ i ∈ C, D ≤ x i) (small : extra ≤ 1)
    (mean : ∀ (s q : ℕ) (b : Strategy α) (y : α → ℤ) (B : Finset α),
      L=s+1 → Winner s q E b y → 2*mass s+2 ≤ B.card →
      (B.card : ℤ)*(((mass s : ℤ)+1)*q + (2*(mass s : ℤ)+1) - s) + extra ≤
        (2*(mass s : ℤ)+1)*(∑ i ∈ B, demand q E y i)) :
    (h : ℤ)*((mass L : ℤ)+1-2*L) + 2*extra ≤
      room (mass L) h D t (mass L*(t+q) - (2*(mass L : ℤ)+1)*E) (∑ i ∈ C, x i) := by
  classical
  cases L with
  | zero => simp [mass] at h2; omega
  | succ L =>
    have mpos := le_mass (L+1)
    have g : (h : ℤ)*((mass (L+1) : ℤ)+1-2*((L+1 : ℕ) : ℤ)) + 2*extra ≤
        (h : ℤ)*mass (L+1) := by
      rw [Nat.cast_succ]
      linarith only [small, show 2 ≤ (h : ℤ) by omega,
        mul_nonneg (show 0 ≤ (h : ℤ) by omega) (show 0 ≤ (L : ℤ) by omega)]
    apply propagate t win hc h2 ev fl lb g
    intro t q a x j win fl hj hjx
    obtain ⟨y, next, eq⟩ := reserve win hjx.le
    have er : (C.erase j).card = h := by rw [Finset.card_erase_of_mem hj, hc]; omega
    rw [mass_succ] at hm
    have cut := mean L q a y (C.erase j) rfl next (by omega)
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

theorem sharp_demand {L q h : ℕ} {E u : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L < h) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (lb : ∀ i ∈ C, u ≤ demand q E x i) :
    (2*(mass L : ℤ)-h)*u + (h : ℤ)*(((mass L : ℤ)+1)*q + sharpConstant L) ≤
      2*(mass L : ℤ)*(∑ i ∈ C, demand q E x i) := by
  let y (i : α) := demand q E x i + (E-q)
  have w : Winner L q E a y := winner_mono win (by intro i; unfold y demand; omega)
  have hy : ∀ i ∈ C, E-q ≤ y i := by
    intro i _
    unfold y demand
    omega
  have low : ∀ i ∈ C, u+(E-q) ≤ y i := fun i hi => by unfold y; have := lb i hi; omega
  have bound := sharp_room_aux (extra := 0) 0 w hc hm h2 ev hy low (by omega) (by
    intro s qs b x B _ ok size
    obtain ⟨U, _, card, avg⟩ := small_block (m := 2*mass s+1) (demand qs E x) B rfl (by omega)
    have p := sharp_full ok card
    push_cast at avg
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_left p (show 0 ≤ (B.card : ℤ) by omega)).trans avg)
  have eq : (∑ i ∈ C, y i) = (∑ i ∈ C, demand q E x i) + ((h : ℤ)+1)*(E-q) := by
    unfold y
    rw [Finset.sum_add_distrib]
    simp [hc, mul_sub]
  rw [eq] at bound
  unfold room at bound
  unfold sharpConstant
  linarith only [bound]

private theorem sharp_protected_block {r : ℕ} {B : Finset α} (a : Strategy α)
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

private theorem sharp_no_uniform {L q : ℕ} {E z : ℤ} {a : Strategy α} {x : α → ℤ}
    {B : Finset α} (big : 2 ≤ L) (win : Winner L q E a x)
    (size : 2*mass L+2 ≤ B.card) (uniform : ∀ i ∈ B, demand q E x i = z)
    (tight : (2*(mass L : ℤ)+1)*z = ((mass L : ℤ)+1)*q + (2*(mass L : ℤ)+1) - L) : False := by
  classical
  have low := mass_twice L
  have hp : 0 < z := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(mass L : ℤ)+1 by omega)
    rw [mul_zero, tight]
    have := mul_nonneg (show 0 ≤ (mass L : ℤ)+1 by omega) (show 0 ≤ (q : ℤ) by omega)
    omega
  cases q with
  | zero =>
    have b := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega)
      (show 0 ≤ 2*(mass L : ℤ)+1 by omega)
    simp only [Nat.cast_zero, mul_zero, zero_add] at tight
    omega
  | succ q =>
    obtain ⟨b, A, sub, card, safe⟩ := sharp_protected_block a size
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
    have room := sharp_demand (h := mass L+1) (winner_after win b)
      (by rw [Finset.card_insert_of_notMem nj, card]) (by omega) (by omega)
      (mass_even_next (by omega)) lb
    rw [Nat.cast_succ] at tight room
    unfold sharpConstant at room
    have pos := mul_nonneg (show 0 ≤ (mass L : ℤ)+1 by omega) (show 0 ≤ (mass L : ℤ)-L-1 by omega)
    linarith only [room, mul_le_mul_of_nonneg_left sum (show 0 ≤ 2*(mass L : ℤ) by omega),
      congrArg (fun v : ℤ => ((mass L : ℤ)+1)*v) tight, pos]

/-- Strict for every subset larger than the basic 2m+1 block. -/
theorem sharp_strict_mean {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    {B : Finset α} (big : 2 ≤ L) (win : Winner L q E a x)
    (size : 2*mass L+2 ≤ B.card) :
    (B.card : ℤ)*(((mass L : ℤ)+1)*q + (2*(mass L : ℤ)+1) - L) <
      (2*(mass L : ℤ)+1)*(∑ i ∈ B, demand q E x i) := by
  classical
  apply lt_of_not_ge
  intro bad
  obtain ⟨j, hj, mx⟩ := B.exists_max_image (demand q E x) (Finset.card_pos.mp (by omega))
  obtain ⟨C, _, hc, avg⟩ := small_block (m := 2*mass L+1) (demand q E x) (B.erase j)
    (Finset.card_erase_of_mem hj) (by omega)
  have bound := sharp_full win hc
  rw [Finset.sum_erase_eq_sub hj, Int.ofNat_sub (by omega : 1 ≤ B.card)] at avg
  push_cast at avg
  have a := (mul_le_mul_of_nonneg_left bound (show 0 ≤ (B.card : ℤ)-1 by omega)).trans avg
  have maxBound : (∑ i ∈ B, demand q E x i) ≤ (B.card : ℤ)*demand q E x j := by
    simpa using B.sum_le_card_nsmul (demand q E x) (demand q E x j) mx
  have pos : 0 < 2*(mass L : ℤ)+1 := by omega
  have tight : (2*(mass L : ℤ)+1)*demand q E x j = ((mass L : ℤ)+1)*q + (2*(mass L : ℤ)+1) - L := by
    apply le_antisymm
    · linarith only [a, bad]
    · apply le_of_mul_le_mul_left _ (show 0 < (B.card : ℤ)-1 by omega)
      linarith only [a, mul_le_mul_of_nonneg_left maxBound pos.le]
  apply sharp_no_uniform big win size _ tight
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

theorem sharp_strict_demand {L q h : ℕ} {E u : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (big : 3 ≤ L) (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L < h) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (lb : ∀ i ∈ C, u ≤ demand q E x i) :
    (2*(mass L : ℤ)-h)*u + (h : ℤ)*(((mass L : ℤ)+1)*q + sharpConstant L) <
      2*(mass L : ℤ)*(∑ i ∈ C, demand q E x i) := by
  let y (i : α) := demand q E x i + (E-q)
  have w : Winner L q E a y := winner_mono win (by intro i; unfold y demand; omega)
  have hy : ∀ i ∈ C, E-q ≤ y i := by
    intro i _
    unfold y demand
    omega
  have low : ∀ i ∈ C, u+(E-q) ≤ y i := fun i hi => by unfold y; have := lb i hi; omega
  have bound := sharp_room_aux (extra := 1) 0 w hc hm h2 ev hy low (by omega) (by
    intro s qs b x B eq ok size
    exact Int.add_one_le_iff.mpr (sharp_strict_mean (by omega) ok size))
  have eq : (∑ i ∈ C, y i) = (∑ i ∈ C, demand q E x i) + ((h : ℤ)+1)*(E-q) := by
    unfold y
    rw [Finset.sum_add_distrib]
    simp [hc, mul_sub]
  rw [eq] at bound
  unfold room at bound
  unfold sharpConstant
  linarith only [bound]

/-- The finite prefix inequality in Theorem 4, with denominators cleared.
    It suffices to choose any H+1 labels and a least-demand label j among them. -/
theorem sharp_prefix {q L : ℕ} {E : ℤ} {a : Strategy α} {j : α} {B : Finset α}
    (pos : 0 < L) (w : List Bool) (win : Winner L (q+w.length) E a (fun _ => 0))
    (size : B.card = mass L+1) (nj : j ∉ B)
    (min : ∀ i ∈ B, demand q E (run a (fun _ => 0) w) j ≤ demand q E (run a (fun _ => 0) w) i) :
    let d := demand q E (run a (fun _ => 0) w)
    let H := (mass L : ℤ)+1
    H*(H*q+sharpConstant L) ≤ H*d j + 2*(mass L : ℤ)*(∑ i ∈ B, d i) ∧
    (3 ≤ L → H*(H*q+sharpConstant L) < H*d j + 2*(mass L : ℤ)*(∑ i ∈ B, d i)) := by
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
  · have b := sharp_demand next card (by omega) (by omega) (mass_even_next pos) lb
    rw [Finset.sum_insert nj, Nat.cast_succ] at b
    unfold d at b
    linarith only [b]
  · intro big
    have b := sharp_strict_demand big next card (by omega) (by omega) (mass_even_next pos) lb
    rw [Finset.sum_insert nj, Nat.cast_succ] at b
    unfold d at b
    linarith only [b]


/-- Initial necessary condition. For L≥3 the integer gap gains one more unit. -/
theorem sharp_gap {n L : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (pos : 0 < L) (card : mass L+2 ≤ K.card) (win : Winner L n E a (fun _ => 0)) :
    sharpConstant L ≤ (mass L : ℤ)*n - (2*(mass L : ℤ)+1)*E ∧
    (3 ≤ L → sharpConstant L + 1 ≤ (mass L : ℤ)*n - (2*(mass L : ℤ)+1)*E) := by
  have low := le_mass L
  have en := winner_budget (K := K) (by omega) win
  obtain ⟨C, _, hc⟩ := Finset.exists_subset_card_eq card
  have eq : ∀ i ∈ C, demand n E (fun _ => 0) i = (n : ℤ)-E := by
    intro i _
    simpa [demand] using (max_eq_right (show 0 ≤ (n : ℤ)-E by omega))
  have lb : ∀ i ∈ C, (n : ℤ)-E ≤ demand n E (fun _ => 0) i := fun i hi => (eq i hi).ge
  have hp : 0 < (mass L : ℤ)+1 := by omega
  constructor
  · have bound := sharp_demand (h := mass L+1) win hc (by omega) (by omega)
      (mass_even_next pos) lb
    rw [Finset.sum_eq_card_nsmul eq, nsmul_eq_mul, hc] at bound
    push_cast at bound
    apply le_of_mul_le_mul_left _ hp
    linarith only [bound]
  · intro big
    have bound := sharp_strict_demand (h := mass L+1) big win hc (by omega) (by omega)
      (mass_even_next pos) lb
    rw [Finset.sum_eq_card_nsmul eq, nsmul_eq_mul, hc] at bound
    push_cast at bound
    apply Int.add_one_le_iff.mpr
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [bound]

theorem sharp_list_three {n : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (card : 9 ≤ K.card) (win : Winner 3 n E a (fun _ => 0)) :
    15*E + 11 ≤ 7*(n : ℤ) := by
  have g := (sharp_gap (by decide : 0 < 3) (K := K) (by exact card) win).2 (by decide)
  rw [show sharpConstant 3 = 10 by decide, show mass 3 = 7 by decide] at g
  omega


/-- Sum the survivors over the two possible last answers. -/
theorem last_round {L : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    (win : Winner L 1 E a x) (C : Finset α) :
    2*((C.card : ℤ)-L) ≤ ∑ i ∈ C, demand 1 E x i := by
  let z (b : Bool) := ((C.filter (fun i => demand 0 E (move a x b) i = 0)).card : ℤ)
  have cap : ∀ b, z b ≤ (L : ℤ) := by
    intro b
    exact Nat.cast_le.mpr (zeros_bound (winner_after (q := 0) win b) C)
  have cnt : 2*(C.card : ℤ) ≤ (∑ i ∈ C, demand 1 E x i) + z false + z true := by
    rw [show 2*(C.card : ℤ) = ∑ _i ∈ C, (2 : ℤ) by simp [mul_comm]]
    unfold z
    rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    cases h : a [] i <;> simp [demand, move, h] <;> split_ifs <;> omega
  linarith only [cnt, cap false, cap true]

private theorem protect_one (q : ℕ) (a : Strategy α) (x : α → ℤ) (i : α) :
    ∃ w : List Bool, w.length = q ∧ run a x w i = x i := by
  induction q generalizing a x with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ q ih =>
    obtain ⟨w, len, ok⟩ := ih (after a (a [] i)) (move a x (a [] i))
    exact ⟨a [] i :: w, by simp [len], by rw [run, ok]; simp [move]⟩

private theorem saturated {q L : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    (win : Winner L q E a x) (C : Finset α)
    (full : (C.filter (fun i => demand q E x i = 0)).card = L) :
    ((C.card : ℤ)-L)*((q : ℤ)+1) ≤ ∑ i ∈ C, demand q E x i := by
  classical
  let Z := C.filter (fun i => demand q E x i = 0)
  have sub : Z ⊆ C := Finset.filter_subset _ _
  have card : Z.card = L := full
  have lb : ∀ i ∈ C \ Z, (q : ℤ)+1 ≤ demand q E x i := by
    intro i hi
    obtain ⟨_, ni⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨w, len, ok⟩ := protect_one q a x i
    have big : E < x i := by
      apply lt_of_not_ge
      intro good
      apply win
      refine ⟨w, len, insert i Z, by rw [Finset.card_insert_of_notMem ni, card], ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hz
      · exact ok.le.trans good
      · have z := (Finset.mem_filter.mp hz).2
        have b := run_bound a x w j
        unfold demand at z
        omega
    unfold demand
    omega
  have p : (∑ _i ∈ C \ Z, ((q : ℤ)+1)) ≤ ∑ i ∈ C \ Z, demand q E x i :=
    Finset.sum_le_sum lb
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset sub,
    Int.ofNat_sub (Finset.card_le_card sub), card] at p
  exact p.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by
    intro i _ _; unfold demand; omega))

private theorem mass_three {L : ℕ} (h : 3 ≤ L) : 3*L ≤ mass L+2 := by
  induction L, h using Nat.le_induction with
  | base => decide
  | succ L h ih =>
    have := le_mass L
    rw [mass_succ]
    omega

/-- The second bound for all positive residual lengths, simultaneously in L. -/
theorem positive_full {L q : ℕ} {E : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (pos : 1 ≤ q) (win : Winner L q E a x) (hc : C.card = 2*mass L+1) :
    ((mass L : ℤ)+1)*q + 3*((mass L : ℤ)+1) - 2 - 2*L ≤ ∑ i ∈ C, demand q E x i := by
  induction q, pos using Nat.le_induction generalizing L a x C with
  | base =>
    have h := last_round win C
    rw [hc] at h
    push_cast at h ⊢
    linarith only [h]
  | succ q pos ih =>
    cases L with
    | zero =>
      have h := full_demand win hc
      simp [mass] at h ⊢
      omega
    | succ L =>
      let d := demand (q+1) E x
      have nn : ∀ i, 0 ≤ d i := by intro i; unfold d demand; omega
      by_cases many : ∃ b, mass (L+1) < (group a d b C).card
      · obtain ⟨b, hb⟩ := many
        have p := ih (winner_after win b) hc
        have e := step_total (q := q) (E := E) a x b C
        have f : (mass (L+1) : ℤ)+1 ≤ (group a (demand (q+1) E x) b C).card := by
          unfold d at hb
          omega
        rw [Nat.cast_succ q]
        linarith only [e, p, f]
      · have few : ∀ b, (group a d b C).card ≤ mass (L+1) :=
          fun b => Nat.le_of_not_gt (fun h => many ⟨b,h⟩)
        obtain ⟨count, total⟩ := pair_account a d C nn
        have f := few false
        have t := few true
        have zp : 0 < (C.filter (fun i => d i = 0)).card := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp zp
        obtain ⟨mem, zero⟩ := Finset.mem_filter.mp hj
        have jx : x j ≤ E-(q+1 : ℕ) := by unfold d demand at zero; omega
        obtain ⟨y, w, eq⟩ := reserve win jx
        have p : ∀ b, ((mass L : ℤ)+1)*q + 3*((mass L : ℤ)+1) - 2 - 2*L ≤
            ∑ i ∈ C, rest a d b i := by
          intro b
          obtain ⟨B, card, e⟩ := reply_subset a x hc mem zero y eq b (few (!b))
          exact (ih (winner_after w b) (by rw [card, mass_succ])).trans e
        have cap : ((C.filter (fun i => d i = 0)).card : ℤ) ≤ (L : ℤ)+1 := by
          have z := zeros_bound win C
          unfold d
          omega
        by_cases sat : L+1=2 ∧ (C.filter (fun i => d i = 0)).card = L+1
        · have pz := saturated win C sat.2
          have l1 : L=1 := by omega
          subst L
          rw [show mass (1+1) = 3 by decide] at hc ⊢
          rw [hc] at pz
          push_cast at pz ⊢
          linarith only [pz, show 1 ≤ (q : ℤ) by omega]
        have cc : (C.card : ℤ) = 2*(mass (L+1) : ℤ)+1 := by omega
        have rem : ((C.filter (fun i => d i = 0)).card : ℤ) + 2*((L : ℤ)+1) ≤
            (mass (L+1) : ℤ)+2 := by
          by_cases b : 3 ≤ L+1
          · have := mass_three b
            omega
          · cases L with
            | zero => rw [show mass (0+1) = 1 by decide]; omega
            | succ L =>
              have l0 : L = 0 := by omega
              subst L
              rw [show mass (0+1+1) = 3 by decide]
              omega
        have massEq : (mass (L+1) : ℤ) = 2*(mass L : ℤ)+1 := by rw [mass_succ]; push_cast; rfl
        have p0 := p false
        have p1 := p true
        rw [massEq] at cc rem
        rw [massEq, Nat.cast_succ, Nat.cast_succ]
        change _ ≤ ∑ i ∈ C, d i
        linarith only [p0, p1, cap, total, cc, rem]


/-- At list size three the extra unit holds even at arbitrary winning states
    with at least one question left. We permit any common demand lower bound. -/
theorem positive_nine {q : ℕ} {E u : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (pos : 1 ≤ q) (win : Winner 3 q E a x) (hc : C.card = 9)
    (lb : ∀ i ∈ C, u ≤ demand q E x i) :
    6*u + 8*(8*(q : ℤ)+12) ≤ 14*(∑ i ∈ C, demand q E x i) := by
  classical
  induction q using Nat.strong_induction_on generalizing a x u with
  | h q ih =>
    by_cases safe : ∃ j ∈ C, demand q E x j = 0
    · obtain ⟨j, hj, zero⟩ := safe
      have min := (lb j hj).trans zero.le
      have jx : x j ≤ E-q := by unfold demand at zero; omega
      obtain ⟨y, w, eq⟩ := reserve (L := 2) win jx
      have er : (C.erase j).card = 8 := by rw [Finset.card_erase_of_mem hj, hc]
      obtain ⟨B, _, card, avg⟩ := small_block (m := 7) (demand q E y) (C.erase j) er (by decide)
      have b := positive_full pos w (C := B) (by exact card)
      have sum : (∑ i ∈ C.erase j, demand q E y i) = ∑ i ∈ C, demand q E x i := by
        calc
          _ = ∑ i ∈ C.erase j, demand q E x i := by
            apply Finset.sum_congr rfl
            intro i hi
            unfold demand
            rw [eq i (Finset.mem_erase.mp hi).1]
          _ = _ := by rw [Finset.sum_erase_eq_sub hj, zero, sub_zero]
      rw [sum] at avg
      rw [show mass 2 = 3 by decide] at b
      push_cast at b avg
      linarith only [b, avg, min]
    · by_cases final : q = 1
      · subst q
        have b := last_round win C
        rw [hc] at b
        by_cases small : u ≤ 1
        · omega
        · have p : (∑ _i ∈ C, u) ≤ ∑ i ∈ C, demand 1 E x i := Finset.sum_le_sum lb
          rw [Finset.sum_const, nsmul_eq_mul, hc] at p
          push_cast at p ⊢
          linarith only [p, show 2 ≤ u by omega]
      · cases q with
        | zero => omega
        | succ q =>
          let d := demand (q+1) E x
          have nn : ∀ i, 0 ≤ d i := by intro i; unfold d demand; omega
          have z : (C.filter (fun i => d i = 0)).card = 0 := by
            apply Finset.card_eq_zero.mpr
            apply Finset.eq_empty_of_forall_notMem
            intro j hj
            exact safe ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
          have count := (pair_account a d C nn).1
          have many : ∃ b, 5 ≤ (group a d b C).card := by
            by_cases yes : 5 ≤ (group a d false C).card
            · exact ⟨false, yes⟩
            · exact ⟨true, by omega⟩
          obtain ⟨b, hb⟩ := many
          have next := ih q (by omega) (u := u-1) (by omega) (winner_after win b) (by
            intro i hi
            have := lb i hi
            unfold demand move at *
            split <;> omega)
          have step := step_total (q := q) (E := E) a x b C
          unfold d at hb
          omega

theorem positive_list_three {n : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (card : 9 ≤ K.card) (win : Winner 3 n E a (fun _ => 0)) :
    15*E + 12 ≤ 7*(n : ℤ) := by
  have en := winner_budget (K := K) (by omega) win
  by_cases pos : 1 ≤ n
  · obtain ⟨C, _, hc⟩ := Finset.exists_subset_card_eq card
    have eq : ∀ i ∈ C, demand n E (fun _ => 0) i = (n : ℤ)-E := by
      intro i _
      simpa [demand] using (max_eq_right (show 0 ≤ (n : ℤ)-E by omega))
    have b := positive_nine pos win hc (fun i hi => (eq i hi).ge)
    rw [Finset.sum_eq_card_nsmul eq, nsmul_eq_mul, hc] at b
    push_cast at b
    linarith only [b]
  · omega

/-- An explicit positive correction at the last step, also valid at earlier steps. -/
def correction (L h : ℕ) : ℤ :=
  min (h : ℤ) ((4*(L : ℤ)-2)*((h : ℤ)-mass L))

theorem correction_pos {L h : ℕ} (p : 0 < L) (wide : mass L < h) : 0 < correction L h := by
  exact lt_min (by omega) (mul_pos (by omega) (by omega))

/-- For positive residual length and every even m<h≤2m. -/
theorem positive_demand {L q h : ℕ} {E u : ℤ} {a : Strategy α} {x : α → ℤ}
    {C : Finset α} (pl : 0 < L) (pos : 1 ≤ q) (win : Winner L q E a x)
    (hc : C.card = h+1) (hm : mass L < h) (h2 : h ≤ 2*mass L) (ev : ∃ d : ℕ, h=2*d)
    (lb : ∀ i ∈ C, u ≤ demand q E x i) :
    (2*(mass L : ℤ)-h)*u + (h : ℤ)*(((mass L : ℤ)+1)*q + 3*((mass L : ℤ)+1)-4*L-1)
      + correction L h ≤ 2*(mass L : ℤ)*(∑ i ∈ C, demand q E x i) := by
  classical
  have lp := le_mass L
  have mp : 0 ≤ (mass L : ℤ) := by omega
  have hp : 0 ≤ (h : ℤ) := by omega
  have cf : 0 ≤ 2*(mass L : ℤ)-h := by omega
  have cg : correction L h ≤ (h : ℤ) := min_le_left _ _
  induction q using Nat.strong_induction_on generalizing a x u with
  | h q ih =>
    by_cases safe : ∃ j ∈ C, demand q E x j = 0
    · obtain ⟨j, hj, zero⟩ := safe
      have min := mul_le_mul_of_nonneg_left ((lb j hj).trans zero.le) cf
      have jx : x j ≤ E-q := by unfold demand at zero; omega
      cases L with
      | zero => omega
      | succ L =>
        obtain ⟨y, w, eq⟩ := reserve win jx
        have er : (C.erase j).card = h := by rw [Finset.card_erase_of_mem hj, hc]; omega
        obtain ⟨B, _, card, avg⟩ := small_block (m := mass (L+1)) (demand q E y)
          (C.erase j) er hm.le
        have b := positive_full pos w (C := B) (by rw [card, mass_succ])
        have sum : (∑ i ∈ C.erase j, demand q E y i) = ∑ i ∈ C, demand q E x i := by
          calc
            _ = ∑ i ∈ C.erase j, demand q E x i := by
              apply Finset.sum_congr rfl
              intro i hi
              unfold demand
              rw [eq i (Finset.mem_erase.mp hi).1]
            _ = _ := by rw [Finset.sum_erase_eq_sub hj, zero, sub_zero]
        rw [sum] at avg
        have c := (mul_le_mul_of_nonneg_left b hp).trans avg
        rw [mass_succ] at min c ⊢
        push_cast at min c ⊢
        linarith only [min, c, cg]
    · by_cases final : q = 1
      · subst q
        have b := last_round win C
        rw [hc] at b
        push_cast at b ⊢
        by_cases small : u ≤ 1
        · have c : correction L h ≤ (4*(L : ℤ)-2)*((h : ℤ)-mass L) := min_le_right _ _
          linarith only [c, mul_le_mul_of_nonneg_left b mp, mul_le_mul_of_nonneg_left small cf]
        · have p : (∑ _i ∈ C, u) ≤ ∑ i ∈ C, demand 1 E x i := Finset.sum_le_sum lb
          rw [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_succ] at p
          have u2 := mul_le_mul_of_nonneg_left (show 2 ≤ u by omega)
            (mul_nonneg hp (show 0 ≤ 2*(mass L : ℤ)+1 by omega))
          have l1 := mul_le_mul_of_nonneg_left (show 1 ≤ (L : ℤ) by omega) hp
          linarith only [hp, cg, l1, u2, mul_le_mul_of_nonneg_left p mp]
      · cases q with
        | zero => omega
        | succ q =>
          let d := demand (q+1) E x
          have nn : ∀ i, 0 ≤ d i := by intro i; unfold d demand; omega
          have z : (C.filter (fun i => d i = 0)).card = 0 := by
            apply Finset.card_eq_zero.mpr
            apply Finset.eq_empty_of_forall_notMem
            intro j hj
            exact safe ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩
          have count := (pair_account a d C nn).1
          obtain ⟨r, hr⟩ := ev
          have many : ∃ b, r+1 ≤ (group a d b C).card := by
            by_cases yes : r+1 ≤ (group a d false C).card
            · exact ⟨false, yes⟩
            · exact ⟨true, by omega⟩
          obtain ⟨b, hb⟩ := many
          have next := ih q (by omega) (u := u-1) (by omega) (winner_after win b) (by
            intro i hi
            have := lb i hi
            unfold demand move at *
            split <;> omega)
          have step := step_total (q := q) (E := E) a x b C
          unfold d at hb
          have diff : 2*(∑ i ∈ C, demand q E (move a x b) i) + (h : ℤ)+2 ≤
              2*(∑ i ∈ C, demand (q+1) E x i) := by omega
          rw [Nat.cast_succ]
          linarith only [next, mul_le_mul_of_nonneg_left diff mp]

/-- General positive-length root inequality. -/
theorem positive_gap {n L : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (pl : 0 < L) (pn : 1 ≤ n) (card : mass L+2 ≤ K.card) (win : Winner L n E a (fun _ => 0)) :
    3*((mass L : ℤ)+1)-4*L ≤ (mass L : ℤ)*n - (2*(mass L : ℤ)+1)*E := by
  have low := le_mass L
  have en := winner_budget (K := K) (by omega) win
  obtain ⟨C, _, hc⟩ := Finset.exists_subset_card_eq card
  have eq : ∀ i ∈ C, demand n E (fun _ => 0) i = (n : ℤ)-E := by
    intro i _
    simpa [demand] using (max_eq_right (show 0 ≤ (n : ℤ)-E by omega))
  have bound := positive_demand (h := mass L+1) pl pn win hc (by omega) (by omega)
    (mass_even_next pl) (fun i hi => (eq i hi).ge)
  rw [Finset.sum_eq_card_nsmul eq, nsmul_eq_mul, hc] at bound
  push_cast at bound
  have b : 3*((mass L : ℤ)+1)-4*L-1 < (mass L : ℤ)*n - (2*(mass L : ℤ)+1)*E := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (mass L : ℤ)+1 by omega)
    linarith only [bound, correction_pos (h := mass L+1) pl (by omega)]
  omega

/-- On any prefix choose one least-demand label and any h followers.
    The initial state is the genuine zero-error state. -/
theorem positive_prefix {q L h : ℕ} {E : ℤ} {a : Strategy α} {j : α} {B : Finset α}
    (pl : 0 < L) (pos : 1 ≤ q) (w : List Bool) (win : Winner L (q+w.length) E a (fun _ => 0))
    (hm : mass L < h) (h2 : h ≤ 2*mass L) (ev : ∃ r : ℕ, h=2*r)
    (size : B.card = h) (nj : j ∉ B)
    (min : ∀ i ∈ B, demand q E (run a (fun _ => 0) w) j ≤ demand q E (run a (fun _ => 0) w) i) :
    let d := demand q E (run a (fun _ => 0) w)
    let H := (mass L : ℤ)+1
    (h : ℤ)*(H*q+3*H-4*L-1)+correction L h ≤
      (h : ℤ)*d j + 2*(mass L : ℤ)*(∑ i ∈ B, d i) := by
  classical
  let d := demand q E (run a (fun _ => 0) w)
  have next := winner_prefix w win
  have card : (insert j B).card = h+1 := by rw [Finset.card_insert_of_notMem nj, size]
  have lb : ∀ i ∈ insert j B, d j ≤ d i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | ht
    · exact le_rfl
    · exact min i ht
  have b := positive_demand pl pos next card hm h2 ev lb
  rw [Finset.sum_insert nj] at b
  unfold d at b
  dsimp only
  linarith only [b]

end P004
