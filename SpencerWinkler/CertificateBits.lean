/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.BitReplay
public import SpencerWinkler.ExactOutput
public import SpencerWinkler.PolyRat

@[expose] public section

/-! One realizer for the complete output, including normalization and
    the distinguished unit row of the reviewed specification. -/
namespace P004.Paper.Synthesis
open Poly
variable {I : Type} {n : I → ℕ} {x : I → W} {L : I → ℕ}

theorem unit_word (hL : UN n x L) (hx : Sized n x) :
    PL n x qword (fun i => List.replicate (L i) (0:ℚ) ++ [1]) := by
  have zs := PL.tabulate (f:=qword) (fun _ _ => (0:ℚ)) hL (P.const _) hx
  have ones : PL n x qword (fun _ => [1]) := P.const _
  exact (PL.append zs ones).congr (fun i => by
    have h (l : List ℕ) : l.map (fun _ => (0:ℚ)) = List.replicate l.length 0 := by
      induction l <;> simp_all [List.replicate_succ]
    simp [h])

theorem write_solution (hL : UN n x L) (hl : ∀ i, 1 ≤ L i)
    (cuts : PL n x unary (fun i => selected (L i))) (hx : Sized n x) :
    P n x (fun i => bits (solution (L i))) := by
  have ix (i : I) : ∀ r ∈ selected (L i), r < width (L i) :=
    (generate_spec (hl i) (lower_price _)).2.1
  obtain ⟨p,att⟩ := replay_poly operations hL cuts (fun i => selected_length (hl i)) ix hx
  have r := (generate_poly operations hL p hx).1
  have t := PL.cons (u:=fun i => List.replicate (L i) (0:ℚ) ++ [1]) (unit_word hL hx) r
  exact asBits (c:=fun i => solution (L i)) p att t hx

end P004.Paper.Synthesis
