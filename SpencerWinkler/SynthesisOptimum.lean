/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisSpec
public import SpencerWinkler.Heat

@[expose] public section

/-! An exact short certificate without assumptions about the complexity
of a machine implementing the tests. -/
namespace P004.Paper.Synthesis

theorem base_improves (L : ℕ) (hl : 1 ≤ L) : (generate L (base L)).over = true := by
  by_contra! h
  have u := (generate_spec hl (le_refl (base L))).2.2.2 (by simpa using h)
  obtain ⟨v,hv⟩ := Transfer.value_exists L
  have hv' := strict_cost_lower hl hv
  have hle := u.1 v hv
  unfold base at hle
  push_cast at hle
  exact hv'.not_ge hle

theorem short_optimum (L : ℕ) (hl : 1 ≤ L) :
    ∃ c : Certificate, Certifies L c ∧ Short L c := by
  obtain ⟨xs,hx,_,c,hit,best⟩ := best_replay L (width L) (fuel L)
  obtain ⟨hn,hi,improve,_⟩ := generate_spec hl (le_refl (base L))
  have hc : base L ≤ c := by
    have x := (improve (base_improves L hl)).trans_le (best _ (Nat.lt_succ_of_le hn) hi)
    have h : (base L : ℝ) < c := lt_of_mul_lt_mul_right x (replay_pos _).le
    exact_mod_cast h.le
  obtain ⟨n,i,up,stop⟩ := generate_spec hl hc
  have closed : (generate L c).over = false := by
    by_contra! h
    exact (up (by simpa using h)).not_ge (best _ (Nat.lt_succ_of_le n) i)
  exact ⟨_, (stop closed).2 xs (Nat.le_of_lt_succ hx) hit⟩

end P004.Paper.Synthesis
