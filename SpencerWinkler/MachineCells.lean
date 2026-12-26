/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineTape

@[expose] public section

/-! Tape representation of a stack bank. A live cell has an owner and
    a letter; cells of a given owner occur top first. Pops leave holes.
    Raw input digits stand for letters of the designated stack. -/
namespace P004.Paper.Machine
namespace Sim
open Tape

inductive Aux (I X : Type) where
  | data (i : I) (x : X)
  | hole
  | output (b : Bool)
  deriving Fintype

abbrev Cell (I X : Type) := Bool ⊕ Aux I X
abbrev Cells (I X : Type) := List (Cell I X)
abbrev Strip (I X : Type) := List (Letter (Aux I X))

inductive Control (Q X : Type) where
  | initial
  | ready (q : Q)
  | seek (q : Q)
  | back (q : Q) (result : Option X)
  | emit
  | rewind
  | done
  deriving Fintype

variable {I X Q : Type}

def enc (r : Cells I X) : Strip I X := r.map some

def marked (bs : List Bool) : Cells I X := bs.map fun b => .inr (.output b)

def raw (L : ℕ) : Cells I X := List.replicate L (.inl true)

variable [DecidableEq I] (p : Program I X Q)

def select (i : I) : Cell I X → Option X
  | .inl _ => if i = p.io then some p.read else none
  | .inr (.data j x) => if i = j then some x else none
  | _ => none

def bank (r : Cells I X) : Stacks I X := fun i => r.filterMap (select p i)

def erase (i : I) : Cells I X → Cells I X
  | [] => []
  | c :: r => match select p i c with
    | some _ => .inr .hole :: r
    | none => c :: erase i r

@[simp] theorem bank_empty (i : I) : bank p [] i = [] := rfl

theorem bank_raw (L : ℕ) : bank p (raw L) = p.input L := by
  funext i
  by_cases h : i = p.io
  · induction L with
    | zero => simp [raw, Program.input]
    | succ L ih =>
      simp [raw, List.replicate_succ, bank, select, Program.input, h] at ih ⊢
  · induction L with
    | zero => simp [raw, Program.input]
    | succ L ih =>
      simp [raw, List.replicate_succ, bank, select, Program.input, h] at ih ⊢

theorem bank_data (i : I) (x : X) (r : Cells I X) :
    bank p (.inr (.data i x) :: r) = Function.update (bank p r) i (x :: bank p r i) := by
  funext j
  by_cases h : j = i <;> simp [bank, select, Function.update, h]

@[simp] theorem bank_hole (r : Cells I X) : bank p (.inr .hole :: r) = bank p r := by
  funext i
  rfl

theorem bank_marked (bs : List Bool) (r : Cells I X) :
    bank p (marked bs ++ r) = bank p r := by
  funext i
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change bank p (.inr (.output b) :: (marked bs ++ r)) i = _
    exact ih

theorem erase_marked (i : I) (bs : List Bool) (r : Cells I X) :
    erase p i (marked bs ++ r) = marked bs ++ erase p i r := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change .inr (.output b) :: erase p i (marked bs ++ r) =
      .inr (.output b) :: (marked bs ++ erase p i r)
    rw [ih]

theorem erase_length (i : I) (r : Cells I X) : (erase p i r).length = r.length := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    rw [erase]
    split <;> simp [ih]

theorem select_unique {i j : I} {c : Cell I X} {x : X}
    (h : select p i c = some x) (ne : j ≠ i) : select p j c = none := by
  rcases c with _ | (_|_|_) <;> simp [select] at h ⊢
  all_goals exact fun eq => ne (eq.trans h.1.symm)

theorem bank_erase (i : I) (r : Cells I X) :
    bank p (erase p i r) = Function.update (bank p r) i (bank p r i).tail := by
  induction r with
  | nil =>
    funext j
    by_cases h : j = i <;> simp [Function.update,h,erase]
  | cons c r ih =>
    rw [erase]
    cases h : select p i c with
    | none =>
      funext j
      have h' := congrFun ih j
      by_cases hj : j = i
      · subst j
        simpa [bank, h] using h'
      · cases g : select p j c <;> simp [bank, h, hj, g] at h' ⊢ <;> exact h'
    | some x =>
      rw [bank_hole]
      funext j
      by_cases hj : j = i
      · subst j
        simp [bank, h]
      · simp [bank, hj, select_unique p h hj]

theorem bank_length (r : Cells I X) (i : I) : (bank p r i).length ≤ r.length :=
  List.length_filterMap_le _ _

end Sim
end P004.Paper.Machine
