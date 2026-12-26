/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Sharp
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
A four-question binary feedback strategy for nine messages with list size
three and one allowed error. All sixteen received words are checked by
kernel reduction, using the same definition of Winner as in Survival.lean.
-/
namespace P004

/-- For each history list precisely the labels that send true. The history
    is in chronological order. The strategy is used for four questions. -/
def nineCode (w : List Bool) (i : Fin 9) : Bool :=
  let labels : List ℕ := match w with
  | [] => [0,1,2,3]
  | [false] => [0,1,2,4,5]
  | [true] => [0,1,4,5]
  | [false,false] => [3,4,6]
  | [false,true] => [0,1,2,4]
  | [true,false] => [0,1,2]
  | [true,true] => [0,2,3]
  | [false,false,false] => [5,7]
  | [false,false,true] => [3,4]
  | [false,true,false] => [4,6]
  | [false,true,true] => [0,1]
  | [true,false,false] => [2,6]
  | [true,false,true] => [0]
  | [true,true,false] => [0]
  | [true,true,true] => [1]
  | _ => []
  labels.contains i.val

def nineSurvivors (w : List Bool) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => run nineCode (fun _ => 0) w i ≤ 1)

theorem nineCode_check (w : List Bool) (hw : w.length = 4) : (nineSurvivors w).card ≤ 3 := by
  rcases w with _ | ⟨a,w⟩
  · simp at hw
  rcases w with _ | ⟨b,w⟩
  · simp at hw
  rcases w with _ | ⟨c,w⟩
  · simp at hw
  rcases w with _ | ⟨d,w⟩
  · simp at hw
  rcases w with _ | ⟨e,w⟩
  · cases a <;> cases b <;> cases c <;> cases d <;> decide
  · simp at hw

theorem nineCode_wins : Winner 3 4 1 nineCode (fun _ => 0) := by
  rintro ⟨w, hw, W, card, pass⟩
  have sub : W ⊆ nineSurvivors w :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, pass i hi⟩
  have := (Finset.card_le_card sub).trans (nineCode_check w hw)
  omega

theorem thirteen_achievable :
    ∃ (n : ℕ) (E : ℤ) (a : Strategy (Fin 9)),
      0 ≤ E ∧ Winner 3 n E a (fun _ => 0) ∧ 7*(n : ℤ)-15*E = 13 :=
  ⟨4, 1, nineCode, by decide, nineCode_wins, by decide⟩

end P004
