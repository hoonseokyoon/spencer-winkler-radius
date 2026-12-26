/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MainProof

@[expose] public section
open P004.Paper
namespace SpencerWinkler

/-- The discrete game reduces to a real path problem for every positive list size. -/
theorem reduction : A := P004.Paper.theoremA

/-- One polynomial-time machine prints exact certificates for every positive list size in unary. -/
theorem synthesis : B := P004.Paper.theoremB

/-- Finite block bounds for fixed message counts and impossibility at the endpoint. -/
theorem fixedMessages : FixedMessages := P004.Paper.fixed_messages

/-- Exact radii for lists one through four, with equality cases for lists one through three. -/
theorem smallLists : Cases := P004.Paper.paper_cases

/-- Comparison with the explicit benchmark, first finite separations and sharp additive constants. -/
theorem comparison : C := P004.Paper.theoremC

/-- The volume limits and the ratio of maximal message counts for fixed positive error budgets. -/
theorem fixedErrors : D := P004.Paper.theoremD

/-- The conjunction of all six results with no further hypotheses. -/
theorem main : Main := P004.Paper.paper_main

end SpencerWinkler
