/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Assembly
public import SpencerWinkler.Uniform
public import SpencerWinkler.MachinePoly

@[expose] public section

/-! The complete proof of the reviewed P004 statement. -/
namespace P004.Paper

theorem theoremB : B := by
  apply Poly.B_of_words (f:=fun i => Synthesis.solution i.val)
  · intro i
    obtain ⟨h,s,_⟩ := Synthesis.solution_spec i.val i.property
    exact ⟨h,s⟩
  · exact Synthesis.uniform_solution

/-- All six targets, without external hypotheses. -/
theorem paper_main : Main :=
  ⟨theoremA, theoremB, fixed_messages, paper_cases, theoremC, theoremD⟩

end P004.Paper
