/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Encoding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! A finite collection of stacks with one operation per instruction.
    The number and alphabet of the stacks are fixed by the program.
    Empty pops return none, and halt is absorbing. -/
namespace P004.Paper.Machine

inductive Cmd (I X Q : Type) where
  | push (i : I) (x : X) (next : Q)
  | pop (i : I) (next : Option X → Q)
  | halt

structure Program (I X Q : Type) where
  io : I
  read : X
  write : X → Bool
  start : Q
  op : Q → Cmd I X Q

abbrev Stacks (I X : Type) := I → List X

variable {I X Q : Type} [DecidableEq I]

def Program.run (p : Program I X Q) (q : Q) (u : Stacks I X) : Q × Stacks I X :=
  match p.op q with
  | .push i x next => (next, Function.update u i (x :: u i))
  | .pop i next => (next (u i).head?, Function.update u i (u i).tail)
  | .halt => (q,u)

def Program.input (p : Program I X Q) (L : ℕ) : Stacks I X :=
  fun i => if i = p.io then List.replicate L p.read else []

def Program.step (p : Program I X Q) (s : Q × Stacks I X) := p.run s.1 s.2

def Program.outputs (p : Program I X Q) (L t : ℕ) (out : List Bool) : Prop :=
  let s := p.step^[t] (p.start, p.input L)
  p.op s.1 = .halt ∧ (s.2 p.io).reverse.map p.write = out

theorem Program.outputs_mono (p : Program I X Q) {L t u : ℕ} {out : List Bool}
    (h : p.outputs L t out) (hu : t ≤ u) : p.outputs L u out := by
  let s := p.step^[t] (p.start, p.input L)
  have done : p.op s.1 = .halt := h.1
  have fixed : p.step s = s := by simp [step,run,done]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hu
  unfold outputs
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed fixed]
  exact h

end P004.Paper.Machine
