/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.RankFinite

@[expose] public section

/-! The sharp SW margin. The unrestricted inequality already gives 13.
    Equality would require n = 15r+4, E = 7r+1. We construct a path
    B^(8r+4) A^(4r) B^(2r) A^r leaving at least four of nine candidates
    at this budget for every r, including the empty suffix when r = 0.
    A and B mean false and true in the cumulative rank game. -/
namespace P004.Paper
open Rule

namespace NineRanks

variable {w : List Bool} {b : Bool} {i j k s t e : ℕ}

/-- At most one extra error per message. -/
theorem advance (h : i ≤ rankRun 9 w s) (he : s < e) :
    i ≤ rankRun 9 (w ++ [b]) e := by
  rw [rankRun_append, rankStep, ite_eq_right (show e ≠ 0 by omega)]
  have left := h.trans (rankRun_monotone 9 w he.le)
  have right := h.trans (rankRun_monotone 9 w (show s ≤ e-1 by omega))
  exact (halfSide_add b i).ge.trans
    (Nat.add_le_add (halfSide_mono _ left) (halfSide_mono _ right))

/-- Combine a bound on protected ranks at e with another on the other
    ranks at e−1. This works even when several boundary ranks are tied. -/
theorem pair (h : i ≤ rankRun 9 w s) (g : j ≤ rankRun 9 w t)
    (hs : s ≤ e) (ht : t < e) (enough : k ≤ halfSide b i + halfSide (!b) j) :
    k ≤ rankRun 9 (w ++ [b]) e := by
  rw [rankRun_append, rankStep, ite_eq_right (show e ≠ 0 by omega)]
  have left := h.trans (rankRun_monotone 9 w hs)
  have right := g.trans (rankRun_monotone 9 w (show t ≤ e-1 by omega))
  exact enough.trans (Nat.add_le_add (halfSide_mono _ left) (halfSide_mono _ right))

theorem hold (h : i ≤ rankRun 9 w s) (enough : j ≤ halfSide b i) :
    j ≤ rankRun 9 (w ++ [b]) s := by
  rw [rankRun_append, rankStep]
  exact le_trans (enough.trans (halfSide_mono _ h)) (Nat.le_add_right _ _)

/-- Every extra two matches of the odd ranks preserve the leading label
    and move the indicated tail bounds by one. -/
theorem warm (t : ℕ) :
    ∃ w : List Bool, w.length = 2*t+4 ∧
      1 ≤ rankRun 9 w 0 ∧ 4 ≤ rankRun 9 w (t+1) ∧
      6 ≤ rankRun 9 w (t+2) ∧ 9 ≤ rankRun 9 w (t+3) := by
  induction t with
  | zero =>
    exact ⟨[true,true,true,true], by decide +kernel⟩
  | succ t ih =>
    obtain ⟨w, hw, a, c, d, f⟩ := ih
    let u := w ++ [true]
    have a' : 1 ≤ rankRun 9 u 0 := hold a (by decide)
    have b' : 2 ≤ rankRun 9 u (t+1) := hold c (by decide)
    have c' : 5 ≤ rankRun 9 u (t+2) := pair d c le_rfl (by omega) (by decide)
    have d' : 8 ≤ rankRun 9 u (t+3) := pair f d le_rfl (by omega) (by decide)
    have f' : 9 ≤ rankRun 9 u (t+4) := advance f (by omega)
    refine ⟨u ++ [true], by simp [u, hw]; omega, hold a' (by decide),
      pair c' b' (by omega) (by omega) (by decide),
      pair d' c' (by omega) (by omega) (by decide),
      pair f' d' (by omega) (by omega) (by decide)⟩

/-- The next 4r replies protect even ranks. The lower two pairs repeat
    their two-step pattern, while the first pair closes its gap. -/
theorem even_block (r u : ℕ) (hu : u ≤ 2*r) :
    ∃ w : List Bool, w.length = 8*r+4+2*u ∧
      1 ≤ rankRun 9 w (2*u) ∧ 2 ≤ rankRun 9 w (4*r+1) ∧
      4 ≤ rankRun 9 w (4*r+1+u) ∧ 6 ≤ rankRun 9 w (4*r+2+u) := by
  induction u with
  | zero =>
    obtain ⟨w, hw, a, c, d, _⟩ := warm (4*r)
    exact ⟨w, by omega, a, le_trans (by decide) c, c, d⟩
  | succ u ih =>
    obtain ⟨w, hw, a, b, c, d⟩ := ih (by omega)
    let v := w ++ [false]
    have a' : 1 ≤ rankRun 9 v (2*u+1) := advance a (by omega)
    have b' : 2 ≤ rankRun 9 v (4*r+1) := pair b a le_rfl (by omega) (by decide)
    have c' : 3 ≤ rankRun 9 v (4*r+1+u) := pair c a le_rfl (by omega) (by decide)
    have d' : 5 ≤ rankRun 9 v (4*r+2+u) := pair d c le_rfl (by omega) (by decide)
    have f' : 6 ≤ rankRun 9 v (4*r+3+u) := advance d (by omega)
    refine ⟨v ++ [false], by simp [v, hw]; omega, advance a' (by omega),
      pair b' a' le_rfl (by omega) (by decide),
      pair d' c' (by omega) (by omega) (by decide),
      pair f' d' (by omega) (by omega) (by decide)⟩

/-- Another 2r odd-rank replies bring the second and third bounds
    together. The fourth and fifth advance by one every two replies. -/
theorem odd_block (r u : ℕ) (hu : u ≤ r) :
    ∃ w : List Bool, w.length = 12*r+4+2*u ∧
      2 ≤ rankRun 9 w (4*r+1+2*u) ∧ 3 ≤ rankRun 9 w (6*r+1) ∧
      4 ≤ rankRun 9 w (6*r+1+u) ∧ 5 ≤ rankRun 9 w (6*r+2+u) := by
  induction u with
  | zero =>
    obtain ⟨w, hw, _, b, c, d⟩ := even_block r (2*r) le_rfl
    rw [show 4*r+1+2*r = 6*r+1 by omega] at c
    rw [show 4*r+2+2*r = 6*r+2 by omega] at d
    exact ⟨w, by omega, b, le_trans (by decide) c, c, le_trans (by decide) d⟩
  | succ u ih =>
    obtain ⟨w, hw, b, c, d, f⟩ := ih (by omega)
    let v := w ++ [true]
    have b' : 2 ≤ rankRun 9 v (4*r+2+2*u) := advance b (by omega)
    have c' : 3 ≤ rankRun 9 v (6*r+1) := pair c b le_rfl (by omega) (by decide)
    have f' : 5 ≤ rankRun 9 v (6*r+2+u) := pair f d le_rfl (by omega) (by decide)
    refine ⟨v ++ [true], by simp [v, hw]; omega, advance b' (by omega),
      pair c' b' le_rfl (by omega) (by decide),
      pair f' c' (by omega) (by omega) (by decide),
      advance f' (by omega)⟩

theorem finish (r u : ℕ) (hu : u ≤ r) :
    ∃ w : List Bool, w.length = 14*r+4+u ∧
      3 ≤ rankRun 9 w (6*r+1+u) ∧ 4 ≤ rankRun 9 w (7*r+1) := by
  induction u with
  | zero =>
    obtain ⟨w, hw, _, c, d, _⟩ := odd_block r r le_rfl
    rw [show 6*r+1+r = 7*r+1 by omega] at d
    exact ⟨w, by omega, c, d⟩
  | succ u ih =>
    obtain ⟨w, hw, c, d⟩ := ih (by omega)
    exact ⟨w ++ [false], by simp [hw]; omega, advance c (by omega),
      pair d c le_rfl (by omega) (by decide)⟩

theorem bad_word (r : ℕ) :
    ∃ w : List Bool, w.length = 15*r+4 ∧ 4 ≤ rankRun 9 w (7*r+1) := by
  obtain ⟨w, hw, _, bad⟩ := finish r r le_rfl
  exact ⟨w, by omega, bad⟩

end NineRanks

theorem sw_margin : Margin sw 14 := by
  intro n K E hn hk win
  have hw : Can free 3 n K E := by
    obtain ⟨p,a,_,h⟩ := win
    exact ⟨p, a, by simp, h⟩
  have h13 := free_margin n K E hn hk hw
  by_contra! bad
  let r := n/15
  have hn' : n = 15*r+4 := by unfold r; omega
  have he : E = 7*r+1 := by omega
  obtain ⟨w, len, survivors⟩ := NineRanks.bad_word r
  have h := (can_sw_iff _ _ _ _ |>.mp (can_sw_mono (by decide : 0 < 9) hk win)).2
    w (len.trans hn'.symm)
  rw [he] at h
  omega

/-- Complete finite comparison from Theorem C, with no assumption
    on a threshold, a fluid path, or the volume limit theorem. -/
theorem finite_results : FiniteResults :=
  ⟨first_one, first_two, first_three, free_margin, free_attained, sw_margin, sw_attained⟩


end P004.Paper
