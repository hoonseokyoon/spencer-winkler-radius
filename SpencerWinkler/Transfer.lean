/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Consequences
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The comparison principle, over the reals. The two boundary errors can
    be chosen independently. Adapted from the rational proof in sw/Flow. -/
namespace P004.Paper.Transfer
noncomputable section
abbrev Row := ℕ → ℝ

theorem no_spike {w : Row} {m : ℕ} (left : w 0 ≤ 0) (right : w m ≤ 0)
    (localBound : ∀ i, 0 < i → i < m → 0 < w i →
        2 * w i ≤ w (i-1) + w (i+1)) :
    ∀ i, i ≤ m → w i ≤ 0 := by
  have slope : ∀ i, i < m → 0 < w i → w i < w (i+1) := by
    intro i
    induction i with
    | zero => intro _ h; exact False.elim ((not_lt.mpr left) h)
    | succ i ih =>
      intro hi hp
      have ht := localBound (i+1) (by omega) hi hp
      rw [Nat.add_sub_cancel] at ht
      by_cases hd : 0 < w i
      · linarith only [ht, ih (by omega) hd]
      · linarith only [ht, hp, hd]
  have rev : ∀ k i, m = i + k → w i ≤ 0 := by
    intro k
    induction k with
    | zero => intro i h; simpa [h] using right
    | succ k ih =>
      intro i h
      by_contra! hp
      exact (not_lt.mpr (ih (i+1) (by omega))) (hp.trans (slope i (by omega) hp))
  intro i hi
  exact rev (m-i) i (by omega)

-- Conditions on sorted integer and fluid prefix sums at one letter.
def LocalStep (y z y' z' a : Row) (i : ℕ) : Prop :=
    z' i = max (z i + a i) ((z' (i-1) + z' (i+1))/2) ∧
    y i + a i ≤ y' i ∧
    (y' (i-1) + y' (i+1))/2 ≤ y' i ∧
    (y' i ≤ y i + a i ∨ y' i ≤ (y' (i-1) + y' (i+1))/2 + 1)

def upper (m : ℕ) (b c : ℝ) (i : ℕ) : ℝ := i * ((m : ℝ)-i+b+2*c)
def lower (c : ℝ) (i : ℕ) : ℝ := -(i : ℝ)*c
def Sandwiched (y z : Row) (m : ℕ) (b c : ℝ) : Prop :=
    ∀ i ≤ m, lower c i ≤ y i - z i ∧ y i - z i ≤ upper m b c i

theorem comparison_step {m : ℕ} {b c : ℝ} {y z y' z' a : Row}
    (prev : Sandwiched y z m b c)
    (left : y' 0 = z' 0)
    (right : lower c m ≤ y' m - z' m ∧ y' m - z' m ≤ upper m b c m)
    (localStep : ∀ i, 0 < i → i < m → LocalStep y z y' z' a i) :
    Sandwiched y' z' m b c := by
  have top := no_spike (w := fun j => y' j - z' j - upper m b c j) (m := m)
      (by simp [left, upper]) (sub_nonpos.mpr right.2)
  have bot := no_spike (w := fun j => lower c j - (y' j - z' j)) (m := m)
      (by simp [left, lower]) (sub_nonpos.mpr right.1)
  have curt (i : ℕ) (hi : 0 < i) :
      upper m b c (i-1) + upper m b c (i+1) + 2 = 2 * upper m b c i ∧
      lower c (i-1) + lower c (i+1) = 2 * lower c i := by
    simp only [lower, upper, Nat.cast_sub hi, Nat.cast_one, Nat.cast_add]
    constructor <;> ring
  intro j hj
  constructor
  · apply sub_nonpos.mp (bot ?_ j hj)
    intro i hi him hp
    obtain ⟨zmax, raw, conc, _⟩ := localStep i hi him
    rw [max_def] at zmax
    split at zmax
    · linarith only [zmax, conc, (curt i hi).2]
    · linarith only [zmax, raw, hp, (prev i him.le).1]
  · apply sub_nonpos.mp (top ?_ j hj)
    intro i hi him hp
    obtain ⟨zmax, _, _, raw|conc⟩ := localStep i hi him
    · have he := (le_max_left _ _).trans zmax.ge
      linarith only [he, raw, hp, (prev i him.le).2]
    · have he := (le_max_right _ _).trans zmax.ge
      linarith only [he, conc, (curt i hi).1]

/-- k = 0 is infinite. A positive cut sends the last active flux outside. -/
def edge (k : ℕ) (z : Scores) (b : Bool) (s : ℝ) : ℕ → ℝ
  | 0 => if b then s else 0
  | i+1 => if decide (i % 2 = 1) = b then
      if i+1 = k then s else min s ((z i - z (i+1))/2) else 0

def shift (k : ℕ) (z : Scores) (b : Bool) (s : ℝ) : Scores :=
  fun i => z i + edge k z b s i - edge k z b s (i+1)

def state (k : ℕ) (w : Path) : Scores :=
  w.foldl (fun z a => shift k z a.1 a.2) (fun _ => 0)

def total (z : Scores) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, z j

def Inside (k i : ℕ) : Prop := k = 0 ∨ i < k
def Sorted (k : ℕ) (z : Scores) : Prop := ∀ i, Inside k (i+1) → z (i+1) ≤ z i
def δ (b : Bool) (i : ℕ) : ℝ := if i%2 = 1 then if b then 1 else -1 else 0

theorem shift_zero (z : Scores) (b : Bool) (s : ℝ) :
    shift 0 z b s = step z b s := by
  have e : edge 0 z b s = flow z b s := by
    funext i; cases i <;> simp [edge, flow]
  unfold shift step
  rw [e]

@[simp] theorem state_zero (w : Path) : state 0 w = scores w := by
  simp [state, scores, shift_zero]

theorem app (k : ℕ) (w : Path) (b : Bool) (s : ℝ) :
    state k (w ++ [(b,s)]) = shift k (state k w) b s := by simp [state]

theorem pos_edge {k : ℕ} {z : Scores} (hz : Sorted k z) {s : ℝ}
    (hs : 0 ≤ s) (b : Bool) (i : ℕ) (hi : k = 0 ∨ i ≤ k) :
    0 ≤ edge k z b s i ∧ edge k z b s i ≤ s := by
  cases i with
  | zero => cases b <;> simp [edge, hs]
  | succ i =>
    simp only [edge]
    split
    · split
      · exact ⟨hs,le_rfl⟩
      · exact ⟨le_min hs (div_nonneg (sub_nonneg.mpr (hz i (by unfold Inside; omega))) (by norm_num)),
          min_le_left ..⟩
    · exact ⟨le_rfl,hs⟩

theorem shift_sorted {k : ℕ} {z : Scores} (hz : Sorted k z) {s : ℝ}
    (hs : 0 ≤ s) (b : Bool) : Sorted k (shift k z b s) := by
  intro i hi
  have a := (pos_edge hz hs b i (by unfold Inside at hi; omega)).1
  have c := (pos_edge hz hs b (i+2) (by unfold Inside at hi; omega)).1
  have m : edge k z b s (i+1) ≤ (z i - z (i+1))/2 := by
    rw [edge, ite_eq_right (show i+1 ≠ k by unfold Inside at hi; omega)]
    split
    · exact min_le_right ..
    · linarith [hz i hi]
  unfold shift
  linarith

theorem sorted {w : Path} (h : Legal w) (k : ℕ) : Sorted k (state k w) := by
  induction w using List.reverseRecOn with
  | nil => exact fun _ _ => le_rfl
  | append_singleton w a ih =>
    rw [app]
    exact shift_sorted (ih (fun x hx => h x (by simp [hx]))) (h a (by simp)) _

theorem total_succ (z : Scores) (i : ℕ) : total z (i+1) = total z i + z i :=
  Finset.sum_range_succ z i

theorem total_shift (k : ℕ) (z : Scores) (b : Bool) (s : ℝ) (i : ℕ) :
    total (shift k z b s) i = total z i + edge k z b s 0 - edge k z b s i := by
  induction i with
  | zero => simp [total]
  | succ i ih => rw [total_succ, total_succ z, ih]; unfold shift; ring

theorem idle {i k : ℕ} {b : Bool} {z : Scores} {s : ℝ}
    (h : decide (i % 2 = 1) = b) :
    edge k z b s i = 0 ∧ edge k z b s (i+2) = 0 := by
  subst b
  cases i with
  | zero => simp [edge]
  | succ i =>
    have m : (i+2)%2 = i%2 := by omega
    have t : decide (i%2 = 1) ≠ decide ((i+1)%2 = 1) := by
      simp only [ne_eq, decide_eq_decide]; omega
    simp only [edge, m, ite_eq_right t, and_self]


theorem obstacle {k : ℕ} {z : Scores} (hz : Sorted k z) (b : Bool)
    (i : ℕ) (hi : Inside k (i+1)) :
    total (shift k z b 1) (i+1) =
    max (total z (i+1) + δ b (i+1))
      ((total (shift k z b 1) i + total (shift k z b 1) (i+2))/2) := by
  let x := shift k z b 1
  have conc : (total x i + total x (i+2))/2 ≤ total x (i+1) := by
    rw [total_succ x (i+1), total_succ x i]
    linarith [shift_sorted hz (by norm_num : (0:ℝ) ≤ 1) b i hi]
  have reg : i+1 ≠ k := by unfold Inside at hi; omega
  have e : edge k z b 1 0 - δ b (i+1) = if decide (i%2 = 1) = b then 1 else 0 := by
    rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h <;>
      cases b <;> norm_num [edge, δ, Nat.add_mod, h]
  change total x _ = max _ ((total x _ + total x _)/2)
  have f : total x (i+1) = total z (i+1) + edge k z b 1 0 - edge k z b 1 (i+1) :=
    total_shift ..
  rw [edge.eq_2, ite_eq_right reg] at f
  by_cases ha : decide (i%2 = 1) = b
  · rw [ite_eq_left ha] at e f
    rcases le_total 1 ((z i - z (i+1))/2) with h|h
    · rw [min_eq_left h] at f
      exact le_antisymm (le_max_of_le_left (by linarith)) (max_le (by linarith) conc)
    rw [min_eq_right h] at f
    have hx : x i = x (i+1) := by
      have t := idle (k:=k) (z:=z) (s:=1) ha
      unfold x shift
      rw [t.1,t.2, edge.eq_2, ite_eq_right reg, ite_eq_left ha, min_eq_right h]
      ring
    refine le_antisymm (le_max_of_le_right ?_) (max_le (by linarith) conc)
    rw [total_succ x (i+1), total_succ x i, hx]
    linarith
  · rw [ite_eq_right ha] at e f
    exact le_antisymm (le_max_of_le_left (by linarith)) (max_le (by linarith) conc)

end
end P004.Paper.Transfer
