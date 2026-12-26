/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Asymptotics
public import SpencerWinkler.FluidCases
public import SpencerWinkler.HeatComparison
public import SpencerWinkler.VolumeLimit

@[expose] public section

/-! Direct specializations at the six reviewed statements. -/
namespace P004.Paper

theorem paper_cases : Cases := fluid_cases theoremA
theorem theoremC : C := c_of_a theoremA

theorem main_iff_B : Main ↔ B :=
  ⟨fun h => h.2.1, fun h =>
    ⟨theoremA,h,fixed_messages,paper_cases,theoremC,theoremD⟩⟩

end P004.Paper
