/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.FluidCheck

@[expose] public section

/-! Integer replay. The denominator doubles after each run, so no guard
is needed for half-integral gaps, and the initial state has empty support. -/
namespace P004.Paper.Fluid
noncomputable section

structure Grid where
  den : ℤ
  vec : List ℤ

def Grid.matchesScore (g : Grid) (z : Scores) : Prop :=
  0 < g.den ∧ ∀ i, (g.vec.getD i 0 : ℤ) = (g.den:ℝ) * z i

def Grid.flux (g : Grid) (b : Bool) (s : ℕ) : ℕ → ℤ
  | 0 => if b then 2 * g.den * s else 0
  | i+1 =>
    if decide (i%2 = 1) = b then
      min (2 * g.den * s) (g.vec.getD i 0 - g.vec.getD (i+1) 0)
    else 0

def Grid.advance (g : Grid) (b : Bool) (s : ℕ) (i : ℕ) : ℤ :=
  2 * g.vec.getD i 0 + g.flux b s i - g.flux b s (i+1)

def Grid.update (g : Grid) (b : Bool) (s : ℕ) : Grid :=
  ⟨2 * g.den, (List.range (g.vec.length+1)).map (g.advance b s)⟩

theorem Grid.at_update (g : Grid) (h : 0 < g.den) (b : Bool) (s i : ℕ) :
    (g.update b s).vec.getD i 0 = g.advance b s i := by
  by_cases hi : i < g.vec.length+1
  · unfold Grid.update
    simp [List.getD, hi]
  have hd (j : ℕ) (hj : g.vec.length ≤ j) : g.vec.getD j 0 = 0 := by
    simp [List.getD, List.getElem?_eq_none hj]
  have eq : (g.update b s).vec.getD i 0 = 0 := by
    rw [List.getD, List.getElem?_eq_none]
    · rfl
    simp [update]; omega
  have hz (j : ℕ) (hj : g.vec.length+1 ≤ j) : g.flux b s j = 0 := by
    cases j with
    | zero => omega
    | succ j =>
      rw [flux,hd _ (by omega), hd _ (by omega), sub_zero]
      split
      · -- Here the duration input is nonnegative whenever the grid is valid.
        exact min_eq_right (by positivity)
      rfl
  rw [eq, advance, hd i (by omega), hz i (by omega), hz _ (by omega)]
  simp

theorem Grid.flux_correct {g : Grid} {z : Scores} (h : g.matchesScore z)
    (b : Bool) (s i : ℕ) : (g.flux b s i : ℝ) = (2 * (g.den:ℝ)) * flow z b s i := by
  have hd : 0 < (g.den:ℝ) := by exact_mod_cast h.1
  cases i with
  | zero => cases b <;> simp [flux, flow]
  | succ i =>
    simp only [flux,flow]
    split
    · rw [Int.cast_min, Int.cast_sub, h.2 i, h.2 (i+1),
        mul_min_of_nonneg _ _ (by positivity)]
      push_cast
      congr 1
      ring
    simp

theorem Grid.update_correct {g : Grid} {z : Scores} (h : g.matchesScore z)
    (b : Bool) (s : ℕ) : (g.update b s).matchesScore (step z b s) := by
  constructor
  · change 0 < 2*g.den
    exact mul_pos (by decide) h.1
  intro i
  rw [Grid.at_update g h.1, advance, Int.cast_sub, Int.cast_add, Int.cast_mul,
    h.2, flux_correct h, flux_correct h]
  simp only [step, update, Int.cast_mul, Int.cast_ofNat]
  ring

def replay : Grid → Bool → List ℕ → Grid
  | g, _, [] => g
  | g, b, s::ds => replay (g.update b s) (!b) ds

def start : Grid := ⟨1,[]⟩

theorem replay_correct (b : Bool) (ds : List ℕ) :
    (replay start b ds).matchesScore (scores (alternating b ds)) := by
  have aux (g : Grid) (z : Scores) (hg : g.matchesScore z) (a : Bool) (xs : List ℕ) :
      (replay g a xs).matchesScore
        ((alternating a xs).foldl (fun y t => step y t.1 t.2) z) := by
    induction xs generalizing g z a with
    | nil => exact hg
    | cons s xs ih =>
      rw [replay, alternating, List.foldl_cons]
      exact ih _ _ (Grid.update_correct hg a s) _
  exact aux start (fun _ => 0) (by simp [Grid.matchesScore, start, List.getD]) _ _

def confirms (L : ℕ) (D c : ℤ) (ds : List ℕ) : Bool :=
  let g := replay start true ds
  decide (0 < ds.sum) &&
    decide (D * g.vec.getD L 0 = g.den * c * ds.sum)

theorem confirmed {L : ℕ} {D c : ℤ} {ds : List ℕ} (hD : 0 < D)
    (test : confirms L D c ds) :
    Hits L ((c:ℝ)/D) (alternating true ds) := by
  have legal (a : Bool) (xs : List ℕ) : Legal (alternating a xs) := by
    induction xs generalizing a with
    | nil => simp [alternating, Legal]
    | cons s xs ih =>
      rw [alternating]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      exact ih _ _ hx
  have tm (a : Bool) (xs : List ℕ) : time (alternating a xs) = xs.sum := by
    induction xs generalizing a with
    | nil => simp [alternating, time]
    | cons s xs ih =>
      rw [alternating]
      change (s:ℝ) + time (alternating (!a) xs) = _
      rw [ih, List.sum_cons, Nat.cast_add]
  simp only [confirms, Bool.and_eq_true, decide_eq_true_eq] at test
  refine ⟨legal _ _, by rw [tm]; exact_mod_cast test.1, ?_⟩
  let g := replay start true ds
  have hg := replay_correct true ds
  have he : (D:ℝ)*(g.vec.getD L 0 : ℤ) = (g.den:ℝ) * c * ds.sum := by
    have eq := congrArg (fun v : ℤ => (v:ℝ)) test.2
    simp only [Int.cast_mul, Int.cast_natCast] at eq
    exact eq
  have hp : 0 < (g.den:ℝ) := by exact_mod_cast hg.1
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  rw [tm, div_mul_eq_mul_div, eq_div_iff hd.ne']
  apply mul_left_cancel₀ hp.ne'
  have heq : ((g.vec.getD L 0 : ℤ):ℝ) = _ := hg.2 L
  rw [heq] at he
  linarith only [he]

end
end P004.Paper.Fluid
