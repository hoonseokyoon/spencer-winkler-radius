/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Statement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! The full ranking game from the frozen encoder semantics.
    A true response in the derived path means that the odd ranks match.
    The derived bit may differ from the received bit at every node. -/
namespace P004.Paper

variable {K L n E : ℕ}

/-- Inclusive cumulative population in the first e+1 error layers. -/
def cdf (x : Fin K → ℤ) (e : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => x i ≤ (e : ℤ))).card

def halfSide (b : Bool) (u : ℕ) : ℕ := if b then (u+1)/2 else u/2

def rankStep (p : ℕ → ℕ) (b : Bool) (e : ℕ) : ℕ :=
  halfSide b (p e) + if e = 0 then 0 else halfSide (!b) (p (e-1))

def rankRun (K : ℕ) (w : List Bool) : ℕ → ℕ :=
  w.foldl rankStep (fun _ => K)

theorem winner_iff_cdf {a : Strategy (Fin K)} {x : Fin K → ℤ} :
    Winner L n (E : ℤ) a x ↔
      ∀ w : List Bool, w.length = n → cdf (run a x w) E ≤ L := by
  constructor
  · intro win w hw
    by_contra! bad
    obtain ⟨W, hW, hc⟩ := Finset.exists_subset_card_eq
      (show L + 1 ≤ (Finset.univ.filter (fun i => run a x w i ≤ (E : ℤ))).card from bad)
    exact win ⟨w, hw, W, hc, fun i hi => (Finset.mem_filter.mp (hW hi)).2⟩
  · rintro h ⟨w, hw, W, hc, hW⟩
    have sub : W ⊆ Finset.univ.filter (fun i => run a x w i ≤ (E : ℤ)) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW i hi⟩
    have lt : L+1 ≤ cdf (run a x w) E := hc ▸ Finset.card_le_card sub
    exact Nat.not_succ_le_self L (lt.trans (h w hw))

/-- The rank rule with a possibly nonzero initial state. -/
def Ranked (x : Fin K → ℤ) (n : ℕ) (a : Strategy (Fin K)) : Prop :=
  ∀ w : List Bool, w.length < n →
    ∃ (π : Fin K ≃ Fin K) (b : Bool),
      Monotone (fun i => run a x w (π i)) ∧
      ∀ i, a w (π i) = if i.val % 2 = 0 then b else !b

theorem ranked_exists (x : Fin K → ℤ) (n : ℕ) : ∃ a, Ranked x n a := by
  induction n generalizing x with
  | zero => exact ⟨fun _ _ => false, fun w hw => by omega⟩
  | succ n ih =>
    let π := Tuple.sort x
    let first := fun i => if (π.symm i).val % 2 = 0 then true else false
    let init := fun b i => x i + if first i = b then 0 else 1
    choose t ht using fun b : Bool => ih (init b)
    let a : Strategy (Fin K) := fun w => match w with
      | [] => first
      | b :: u => t b u
    refine ⟨a, ?_⟩
    intro w hw
    cases w with
    | nil =>
      refine ⟨π, true, Tuple.monotone_sort x, ?_⟩
      intro i
      change first (π i) = _
      simp [first]
    | cons b w =>
      rw [List.length_cons] at hw
      exact ht b w (by omega)

theorem pure_exists (n K : ℕ) : ∃ a : Strategy (Fin K), Pure n a :=
  ranked_exists (fun _ => 0) n

theorem Ranked.after {x : Fin K → ℤ} {a : Strategy (Fin K)}
    (ha : Ranked x (n+1) a) (b : Bool) :
    Ranked (move a x b) n (P004.after a b) := by
  intro w hw
  exact ha (b :: w) (by simpa using hw)

theorem cdf_zero (K : ℕ) : cdf (K := K) (fun _ => 0) = (fun _ => K) := by
  ext
  simp [cdf]

theorem cdf_mono (x : Fin K → ℤ) : Monotone (cdf x) := by
  intro i j ij
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at *
  exact ⟨ha.1, by have := ha.2; omega⟩

theorem cdf_le (x : Fin K → ℤ) (e : ℕ) : cdf x e ≤ K := by
  simpa [cdf] using Finset.card_le_card
    (Finset.filter_subset (fun i => x i ≤ (e : ℤ)) Finset.univ)

theorem halfSide_mono (b : Bool) : Monotone (halfSide b) := by
  intro i j hij
  cases b <;> simp [halfSide] <;> omega

theorem rankStep_mono (b : Bool) : Monotone (fun p => rankStep p b) := by
  intro p q h e
  unfold rankStep
  apply Nat.add_le_add (halfSide_mono b (h e))
  split
  · exact le_rfl
  · exact halfSide_mono _ (h _)

theorem rankRun_mono (w : List Bool) : Monotone (fun K => rankRun K w) := by
  have general (p q : ℕ → ℕ) (h : p ≤ q) : w.foldl rankStep p ≤ w.foldl rankStep q := by
    induction w generalizing p q with
    | nil => exact h
    | cons b w ih => exact ih _ _ (rankStep_mono b h)
  intro a b ab
  exact general _ _ (fun _ => ab)

theorem rankRun_append (K : ℕ) (w : List Bool) (b : Bool) :
    rankRun K (w ++ [b]) = rankStep (rankRun K w) b := by
  simp [rankRun, List.foldl_append]

theorem halfSide_add (b : Bool) (m : ℕ) : halfSide b m + halfSide (!b) m = m := by
  cases b <;> simp [halfSide] <;> omega

theorem rankStep_monotone {p : ℕ → ℕ} (hp : Monotone p) (b : Bool) :
    Monotone (rankStep p b) := by
  intro i j h
  unfold rankStep
  apply Nat.add_le_add (halfSide_mono b (hp h))
  split
  · exact Nat.zero_le _
  split
  · omega
  exact halfSide_mono _ (hp (Nat.sub_le_sub_right h 1))

theorem rankRun_monotone (K : ℕ) (w : List Bool) : Monotone (rankRun K w) := by
  induction w using List.reverseRecOn with
  | nil => exact fun _ _ _ => le_rfl
  | append_singleton w b ih =>
    rw [rankRun_append]
    exact rankStep_monotone ih b

theorem rankRun_le (K : ℕ) (w : List Bool) (e : ℕ) : rankRun K w e ≤ K := by
  induction w using List.reverseRecOn generalizing e with
  | nil => exact le_rfl
  | append_singleton w b ih =>
    rw [rankRun_append]
    apply le_trans (b := halfSide b K + halfSide (!b) K) _ (halfSide_add b K).le
    apply Nat.add_le_add (halfSide_mono b (ih e))
    split
    · exact Nat.zero_le _
    exact halfSide_mono _ (ih _)

theorem rankRun_full (K : ℕ) (w : List Bool) {e : ℕ} (h : w.length ≤ e) :
    rankRun K w e = K := by
  induction w using List.reverseRecOn generalizing e with
  | nil => rfl
  | append_singleton w b ih =>
    simp only [List.length_append, List.length_singleton] at h
    rw [rankRun_append, rankStep, ih (e := e) (by omega), ih (by omega)]
    simp [show e ≠ 0 by omega, halfSide_add]

/-! Counting one response. A sorted prefix is precisely the corresponding
    inclusive sublevel set; no choice of order inside a tie affects its size. -/
variable {x : Fin K → ℤ} {π : Fin K ≃ Fin K} {a : Strategy (Fin K)} {b : Bool}

theorem position_iff (hs : Monotone (fun i => x (π i))) (i : Fin K) (e : ℕ) :
    x (π i) ≤ (e : ℤ) ↔ i.val < cdf x e := by
  constructor
  · intro hi
    have sub : (Finset.Iic i).map π.toEmbedding ⊆
        Finset.univ.filter (fun j => x j ≤ (e : ℤ)) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs (Finset.mem_Iic.mp hk)).trans hi⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_map, Fin.card_Iic] at h
    exact h
  · intro hi
    by_contra! bad
    have sub : Finset.univ.filter (fun j => x j ≤ (e : ℤ)) ⊆
        (Finset.Iio i).map π.toEmbedding := by
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      refine Finset.mem_map.mpr ⟨π.symm j, Finset.mem_Iio.mpr ?_, π.apply_symm_apply _⟩
      by_contra! hle
      have := hs hle
      simp only [Equiv.apply_symm_apply] at this
      exact bad.not_ge (this.trans h)
    have h := Finset.card_le_card sub
    rw [Finset.card_map, Fin.card_Iio] at h
    exact hi.not_ge h

def sideSet (x : Fin K → ℤ) (a : Strategy (Fin K)) (v : Bool) (e : ℕ) : Finset (Fin K) :=
  Finset.univ.filter (fun j => x j ≤ (e : ℤ) ∧ a [] j = v)

theorem sideSet_card (hs : Monotone (fun i => x (π i)))
    (ha : ∀ i, a [] (π i) = if i.val % 2 = 0 then b else !b)
    (v : Bool) (e : ℕ) :
    (sideSet x a v e).card = halfSide (decide (v = b)) (cdf x e) := by
  have spec (i : Fin K) : π i ∈ sideSet x a v e ↔
      i.val < cdf x e ∧ i.val % 2 = (if v = b then 0 else 1) := by
    simp only [sideSet, Finset.mem_filter, Finset.mem_univ, true_and, position_iff hs, ha i]
    cases v <;> cases b <;> simp
  rw [← Finset.card_range (halfSide _ _)]
  let f := fun j : Fin K => (π.symm j).val / 2
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨i, rfl⟩ := π.surjective j
    have h := (spec i).mp hj
    rw [Finset.mem_range]
    simp only [f, Equiv.symm_apply_apply]
    by_cases he : v = b <;> simp [halfSide, he] at h ⊢ <;> omega
  · intro j hj k hk he
    obtain ⟨r, rfl⟩ := π.surjective j
    obtain ⟨s, rfl⟩ := π.surjective k
    simp only [f, Equiv.symm_apply_apply] at he
    have hr := (spec r).mp hj
    have hs' := (spec s).mp hk
    exact congrArg π (Fin.ext (by omega))
  · intro j hj
    rw [Finset.mem_range] at hj
    let r := 2*j + if v = b then 0 else 1
    have hr : r < cdf x e := by
      by_cases he : v = b <;> simp [r, halfSide, he] at hj ⊢ <;> omega
    let i : Fin K := ⟨r, hr.trans_le (cdf_le x e)⟩
    refine ⟨π i, (spec i).mpr ⟨hr, ?_⟩, ?_⟩
    · change r % 2 = _
      unfold r
      split <;> omega
    · simp only [f, Equiv.symm_apply_apply, i, r]
      split <;> omega

theorem cdf_move_zero (a : Strategy (Fin K)) (hx : ∀ i, 0 ≤ x i) (v : Bool) :
    cdf (move a x v) 0 = (sideSet x a v 0).card := by
  apply congrArg Finset.card
  ext i
  have := hx i
  simp only [sideSet, Finset.mem_filter, Finset.mem_univ, true_and, move]
  by_cases h : a [] i = v
  · simp [h]
  simp [h]
  omega

theorem cdf_move_succ (a : Strategy (Fin K)) (x : Fin K → ℤ) (v : Bool) (e : ℕ) :
    cdf (move a x v) (e+1) = (sideSet x a v (e+1)).card + (sideSet x a (!v) e).card := by
  have disjoint : Disjoint (sideSet x a v (e+1)) (sideSet x a (!v) e) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h := (Finset.mem_filter.mp hi).2.2
    have h' := (Finset.mem_filter.mp hj).2.2
    cases v <;> simp_all
  rw [← Finset.card_union_of_disjoint disjoint]
  apply congrArg Finset.card
  ext i
  cases h : a [] i <;> cases v <;> simp [sideSet, move, h]

theorem cdf_move (hx : ∀ i, 0 ≤ x i)
    (hs : Monotone (fun i => x (π i)))
    (ha : ∀ i, a [] (π i) = if i.val % 2 = 0 then b else !b)
    (v : Bool) :
    cdf (move a x v) = rankStep (cdf x) (decide (v = b)) := by
  funext e
  cases e with
  | zero => simp [cdf_move_zero a hx, sideSet_card hs ha, rankStep]
  | succ e =>
    rw [cdf_move_succ, sideSet_card hs ha, sideSet_card hs ha]
    cases v <;> cases b <;> simp [rankStep]

theorem rank_move_nonneg (hx : ∀ i, 0 ≤ x i) (a : Strategy (Fin K))
    (v : Bool) (i : Fin K) : 0 ≤ move a x v i := by
  have := hx i
  unfold move
  split <;> omega

theorem Ranked.replay (ha : Ranked x n a) (hx : ∀ i, 0 ≤ x i)
    (w : List Bool) (hw : w.length ≤ n) :
    ∃ v : List Bool, v.length = w.length ∧
      cdf (run a x w) = v.foldl rankStep (cdf x) := by
  induction w generalizing n a x with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons r w ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      obtain ⟨π, b, hs, ha'⟩ := ha [] (by simp)
      obtain ⟨v, hv, he⟩ := ih (ha.after r) (rank_move_nonneg hx a r) (by simpa using hw)
      rw [cdf_move hx (π := π) hs ha'] at he
      exact ⟨decide (r = b) :: v, by simp [hv], he⟩

theorem Ranked.realize (ha : Ranked x n a) (hx : ∀ i, 0 ≤ x i)
    (v : List Bool) (hv : v.length ≤ n) :
    ∃ w : List Bool, w.length = v.length ∧
      cdf (run a x w) = v.foldl rankStep (cdf x) := by
  induction v generalizing n a x with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons s v ih =>
    cases n with
    | zero => simp at hv
    | succ n =>
      obtain ⟨π, b, hs, ha'⟩ := ha [] (by simp)
      let r := if s then b else !b
      have hr : decide (r = b) = s := by cases b <;> cases s <;> rfl
      obtain ⟨w, hw, he⟩ := ih (ha.after r) (rank_move_nonneg hx a r) (by simpa using hv)
      rw [cdf_move hx (π := π) hs ha', hr] at he
      exact ⟨r :: w, by simp [hw], he⟩

theorem cdf_replay (ha : Pure n a) (w : List Bool) (hw : w.length ≤ n) :
    ∃ v : List Bool, v.length = w.length ∧ cdf (run a (fun _ => 0) w) = rankRun K v := by
  obtain ⟨v, hv, he⟩ := Ranked.replay (x := fun _ => 0) (a := a)
    (n := n) ha (fun _ => le_rfl) w hw
  rw [cdf_zero] at he
  exact ⟨v, hv, he⟩

theorem cdf_realize (ha : Pure n a) (v : List Bool) (hv : v.length ≤ n) :
    ∃ w : List Bool, w.length = v.length ∧ cdf (run a (fun _ => 0) w) = rankRun K v := by
  obtain ⟨w, hw, he⟩ := Ranked.realize (x := fun _ => 0) (a := a)
    (n := n) ha (fun _ => le_rfl) v hv
  rw [cdf_zero] at he
  exact ⟨w, hw, he⟩

theorem pure_winner_iff (ha : Pure n a) (L E : ℕ) :
    Winner L n (E : ℤ) a (fun _ => 0) ↔
      ∀ v : List Bool, v.length = n → rankRun K v E ≤ L := by
  rw [winner_iff_cdf]
  constructor
  · intro h v hv
    obtain ⟨w, hw, he⟩ := cdf_realize ha v hv.le
    rw [← he]
    exact h w (hw.trans hv)
  · intro h w hw
    obtain ⟨v, hv, he⟩ := cdf_replay ha w hw.le
    rw [he]
    exact h v (hv.trans hw)

theorem can_sw_iff (L n K E : ℕ) :
    Can .sw L n K E ↔
      0 < K ∧ ∀ w : List Bool, w.length = n → rankRun K w E ≤ L := by
  constructor
  · rintro ⟨pos, a, ha, hw⟩
    exact ⟨pos, (pure_winner_iff (ha rfl) L E).mp hw⟩
  · rintro ⟨pos, h⟩
    obtain ⟨a, ha⟩ := pure_exists n K
    exact ⟨pos, a, fun _ => ha, (pure_winner_iff ha L E).mpr h⟩

theorem can_sw_mono {K' : ℕ} (pos : 0 < K') (le : K' ≤ K) (h : Can .sw L n K E) :
    Can .sw L n K' E := by
  have h' := ((can_sw_iff L n K E).mp h).2
  exact (can_sw_iff L n K' E).mpr ⟨pos, fun w hw =>
    le_trans (rankRun_mono w le E) (h' w hw)⟩

theorem distance_exists (h : L < K) : ∃ d, Distance L n K d := by
  classical
  have bad : ∃ e : ℕ, ∃ w : List Bool, w.length = n ∧ L < rankRun K w e := by
    refine ⟨n, List.replicate n false, by simp, ?_⟩
    rw [rankRun_full K _ (by simp)]
    exact h
  refine ⟨Nat.find bad, h, pure_exists n K, ?_⟩
  intro a ha E
  rw [pure_winner_iff ha]
  constructor
  · intro good
    by_contra! le
    obtain ⟨w, hw, hbad⟩ := Nat.find_spec bad
    exact hbad.not_ge (le_trans (rankRun_monotone K w le) (good w hw))
  · intro lt w hw
    exact le_of_not_gt (fun hn => Nat.find_min bad lt ⟨w, hw, hn⟩)

theorem distance_le_length {d : ℕ} (hd : Distance L n K d) : d ≤ n := by
  by_contra! lt
  obtain ⟨a, ha⟩ := hd.2.1
  have good := (pure_winner_iff ha L n).mp ((hd.2.2 a ha n).mpr lt)
  have le := good (List.replicate n false) (by simp)
  rw [rankRun_full K _ (by simp)] at le
  exact hd.1.not_ge le

theorem rankRun_zero_edge (K : ℕ) (w : List Bool) (b : Bool) :
    rankRun K (w ++ [b]) 0 = halfSide b (rankRun K w 0) := by
  simp [rankRun_append, rankStep]

theorem rankRun_zero_false (K n : ℕ) :
    rankRun K (List.replicate n false) 0 = K / 2 ^ n := by
  induction n with
  | zero => simp [rankRun]
  | succ n ih =>
    rw [List.replicate_succ', rankRun_zero_edge, ih, pow_succ, ← Nat.div_div_eq_div_mul]
    rfl

theorem rankRun_zero_true (K n : ℕ) :
    rankRun K (List.replicate n true) 0 = (K + 2 ^ n - 1) / 2 ^ n := by
  induction n with
  | zero => simp [rankRun]
  | succ n ih =>
    have h : 0 < 2 ^ n := Nat.pow_pos (by decide)
    rw [List.replicate_succ', rankRun_zero_edge, ih, pow_succ, ← Nat.div_div_eq_div_mul,
      show K + 2 ^ n * 2 - 1 = K + 2 ^ n - 1 + 2 ^ n by omega, Nat.add_div_right _ h]
    rfl

theorem rankRun_zero (K : ℕ) (w : List Bool) :
    K / 2 ^ w.length ≤ rankRun K w 0 ∧
      rankRun K w 0 ≤ (K + 2 ^ w.length - 1) / 2 ^ w.length := by
  rw [← rankRun_zero_false, ← rankRun_zero_true]
  induction w using List.reverseRecOn with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | append_singleton w b ih =>
    simp only [List.length_append, List.length_singleton, List.replicate_succ', rankRun_zero_edge]
    cases b <;> simp [halfSide] <;> omega

theorem can_sw_zero (L n K : ℕ) :
    Can .sw L n K 0 ↔ 0 < K ∧ K ≤ L * 2 ^ n := by
  have h : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rw [can_sw_iff, and_congr_right_iff]
  intro _
  constructor
  · intro good
    have p := good (List.replicate n true) (by simp)
    rw [rankRun_zero_true, Nat.div_le_iff_le_mul h] at p
    omega
  · intro hK w hw
    have p := (rankRun_zero K w).2
    rw [hw] at p
    exact p.trans ((Nat.div_le_iff_le_mul h).mpr (by omega))

theorem rankFold_mono (w : List Bool) {p q : ℕ → ℕ} (h : p ≤ q) :
    w.foldl rankStep p ≤ w.foldl rankStep q := by
  induction w generalizing p q with
  | nil => exact h
  | cons b w ih => exact ih (rankStep_mono b h)

theorem can_sw_prefix {a k : ℕ} (p : 0 < k) (h : k * 2 ^ a ≤ K)
    (w : Can .sw L (a+n) K E) : Can .sw L n k E := by
  rw [can_sw_iff] at w ⊢
  refine ⟨p, fun v hv => ?_⟩
  let u := List.replicate a true
  have lower : k ≤ rankRun K u 0 := by
    refine le_trans ?_ (rankRun_zero K u).1
    simp only [u, List.length_replicate]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr h
  have lower' : (fun _ : ℕ => k) ≤ rankRun K u :=
    fun i => lower.trans (rankRun_monotone K u (Nat.zero_le i))
  have rw' : rankRun K (u ++ v) = v.foldl rankStep (rankRun K u) := by
    simp [rankRun, List.foldl_append]
  have upper := w.2 (u ++ v) (by simp [u, hv])
  rw [rw'] at upper
  exact le_trans (rankFold_mono v lower' E) upper

end P004.Paper
