/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.CertificateBits
public import SpencerWinkler.SynthesisPrice

@[expose] public section

/-! No arithmetic parameters, advice, value oracle, or per-size machine. -/
namespace P004.Paper.Synthesis
open Poly

abbrev Inputs := {L : ℕ // 1 ≤ L}

theorem uniform_solution :
    P (fun i : Inputs => i.1) (fun i => List.replicate i.1 true)
      (fun i => bits (solution i.1)) := by
  have h : UN (fun i : Inputs => i.1) (fun i => List.replicate i.1 true)
      (fun i => i.1) := P.input
  have s : Sized (fun i : Inputs => i.1) (fun i => List.replicate i.1 true) := by
    simp only [Sized,List.length_replicate]
    exact Bound.input
  exact write_solution h (fun i => i.2) (selected_poly operations h s) s

end P004.Paper.Synthesis
