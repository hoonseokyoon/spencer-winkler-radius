/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisOptimum
public import SpencerWinkler.SynthesisDyadic
public import SpencerWinkler.DyadicSearch

@[expose] public section

/-! Deterministic bounded bisection. The lower endpoint is always strictly
    below the optimum. One extra failure to certify would give *two* distinct
    replay rates inside the final cell, which the denominator bound forbids. -/
namespace P004.Paper.Synthesis
open Search

def test (L : ℕ) (q : ℚ) := (generate L q).over
def depth (L : ℕ) := 4 * fuel L + 1
def priceAt (L : ℕ) := lower (base L) (test L) (depth L)
def selected (L : ℕ) := (generate L (priceAt L)).cuts
def solution (L : ℕ) := output L (ratio L (selected L)) (selected L)

variable {L : ℕ} {q : ℚ} {v : ℝ}

theorem test_iff (hl : 1 ≤ L) (hv : Value L v) (hq : base L ≤ q) :
    test L q = true ↔ (q:ℝ) < v := by
  obtain ⟨_,_,up,stop⟩ := generate_spec hl hq
  constructor
  · intro h
    exact (lt_div_iff₀ (replay_pos _)).mpr (up h) |>.trans_le
      (hv.1 ⟨_, replay_legal _,replay_pos _,rfl⟩)
  · intro h
    by_contra! no
    exact h.not_ge ((stop (by simpa [test] using no)).1 v hv)

theorem test_over (hl : 1 ≤ L) (hq : base L ≤ q) (h : test L q = true) :
    q < ratio L (generate L q).cuts := by
  have b := (generate_spec hl hq).2.2.1 h
  have t : (q:ℝ) < ratio L (generate L q).cuts := by
    rw [ratio_real, lt_div_iff₀ (replay_pos _)]
    exact b
  exact_mod_cast t

theorem ratio_cap (hv : Value L v) (xs : List ℕ) : (ratio L xs:ℝ) ≤ v := by
  rw [ratio_real]; exact hv.1 ⟨_,replay_legal _,replay_pos _,rfl⟩

theorem lower_price (L : ℕ) : base L ≤ priceAt L := lower_le ..

theorem bracket_price (hl : 1 ≤ L) (hv : Value L v) :
    (priceAt L:ℝ) < v ∧ v ≤ (priceAt L:ℝ) + 1/(2:ℝ)^depth L := by
  have l : (base L:ℝ) < v := by
    unfold base;push_cast; exact strict_cost_lower hl hv
  have u : v ≤ (base L:ℝ)+1 := by
    have h := Transfer.value_cap hv
    have : (1:ℝ)/(2*L+1) ≤ 1 := (div_le_self zero_le_one (by simp))
    have z : 0 ≤ (base L:ℝ) := by unfold base; positivity
    linarith
  exact bracket l u (fun _ => test_iff hl hv) _

theorem selected_better (hl : 1 ≤ L) : priceAt L < ratio L (selected L) := by
  obtain ⟨v,hv⟩ := Transfer.value_exists L
  exact test_over hl (lower_price L)
    ((test_iff hl hv (lower_price L)).mpr (bracket_price hl hv).1)

theorem selected_length (hl : 1 ≤ L) : (selected L).length ≤ fuel L :=
  (generate_spec hl (lower_price L)).1

theorem certified (hl : 1 ≤ L) : test L (ratio L (selected L)) = false := by
  by_contra! no
  obtain ⟨v,hv⟩ := Transfer.value_exists L
  have ok := (lower_price L).trans (selected_better hl).le
  have strict := test_over hl ok (by simpa using no)
  have diff := ratio_sep (selected_length hl) (generate_spec hl ok).1 strict
  have t := (add_lt_add (selected_better hl) (width_lt (fuel L))).trans_le diff
  have cap := ratio_cap hv (generate L (ratio L (selected L))).cuts
  have h := (bracket_price hl hv).2
  unfold depth at h
  have le : ratio L (generate L (ratio L (selected L))).cuts ≤
      priceAt L + 1/(2:ℚ)^(4*fuel L+1) := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact cap.trans h
  exact t.not_ge le

theorem solution_spec (L : ℕ) (hl : 1 ≤ L) :
    Certifies L (solution L) ∧ Short L (solution L) ∧ Value L (solution L).speed := by
  have ok := (lower_price L).trans (selected_better hl).le
  have h := ((generate_spec hl ok).2.2.2 (certified hl)).2 _ (selected_length hl)
    (replay_hits L (selected L))
  exact ⟨h.1,h.2,cert_value h.1⟩

end P004.Paper.Synthesis
