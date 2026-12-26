/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.FluidUnique

@[expose] public section

/-! Equality and the complete four-list consequence of A. -/
namespace P004.Paper
open Fluid
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem unique_one : UniqueShape 1 (1/3) [2,1] := by
  refine rigid_proof (p:=[0,6]) (k:=0) (b:=false) (xs:=rows1.tail)
    (D:=6) (c:=2) (n:=3) (by decide) (by decide) (by norm_num) rfl
    checked1 (by decide +kernel) (by decide +kernel) ?_ ?_
  · norm_num [Reduced, alternating, List.isChain_cons_cons]
  · simpa using confirmed (L:=1) (ds:=[2,1]) (D:=3) (c:=1) (by decide) (by decide +kernel)

theorem unique_three : UniqueShape 3 (65/751) ten := by
  refine rigid_proof (p:=[0,0,0,384512]) (k:=1) (b:=false) (xs:=rows3.tail)
    (D:=384512) (c:=33280) (n:=9) (by decide) (by decide) (by norm_num) rfl
    checked3 (by decide +kernel) (by decide +kernel) ?_ ?_
  · norm_num [Reduced, alternating, ten, List.isChain_cons_cons]
  · exact confirmed (L:=3) (ds:=ten) (D:=751) (c:=65) (by decide) (by decide +kernel)

namespace Fluid
noncomputable section

/-- Five runs of time one. The parameter is the second duration. -/
def family (b : ℝ) : Path :=
  [(true,2/7),(false,b),(true,2/7),(false,2/7-3*b/4),(true,1/7-b/4)]

theorem family_reduced {b : ℝ} (hb : 0 < b) (ht : b ≤ 1/7) : Reduced (family b) := by
  simp [Reduced, family, List.isChain_cons_cons]
  constructor <;> first | assumption | linarith | constructor <;> linarith

theorem family_time (b : ℝ) : time (family b) = 1 := by
  simp [time, family]; ring

theorem family_score {b : ℝ} (hb : 0 < b) (ht : b ≤ 1/7) : scores (family b) 2 = 1/7 := by
  norm_num [scores, family, step, flow]
  simp only [min_eq_right hb.le, min_eq_left ht, neg_zero, zero_add, add_zero,
    min_eq_right (show b/2 ≤ 2/7 by linarith),
    min_eq_right (show b/2/2 ≤ 2/7 - 3*b/4 by linarith)]
  rw [min_eq_left (show 2/7-3*b/4 ≤ (2/7-b+2/7-(b-b/2))/2 by linarith),
    min_eq_left (by linarith)]
  ring

theorem family_injective : Function.Injective family := by
  intro x y he
  simpa [family] using he


def knob (n : ℕ) : ℝ := 1 / (7 * ((n:ℝ)+2))

theorem knob_injective : Function.Injective knob := by
  intro m n h
  have eq : 7*((m:ℝ)+2) = 7*((n:ℝ)+2) := by simpa [knob,one_div] using h
  have : (m:ℝ) = n := by linarith
  exact_mod_cast this

end
end Fluid

theorem infinite_two :
    {w : Path | Reduced w ∧ time w = 1 ∧ Hits 2 (1/7) w}.Infinite := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective
    (family_injective.comp knob_injective))
  rintro x ⟨n,rfl⟩
  have h : 0 < knob n := by unfold knob; positivity
  have hl : knob n ≤ 1/7 := by
    exact one_div_le_one_div_of_le (by norm_num)
      (show (7:ℝ) ≤ 7*((n:ℝ)+2) by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have red := family_reduced h hl
  refine ⟨red,family_time _,reduced_legal red,?_,?_⟩
  · simp [family_time]
  · simp [family_score h hl, family_time]

/-- The only assumption is the discrete reduction A. The real-path extrema,
their certificates and equality classifications above are unconditional. -/
theorem fluid_cases (ha : A) : Cases :=
  ⟨listed_one ha, listed_two ha, listed_three ha, listed_four ha,
    unique_one, unique_three, infinite_two⟩


end P004.Paper
