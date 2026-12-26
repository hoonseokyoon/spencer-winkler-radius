/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisSize
public import SpencerWinkler.PolyData

@[expose] public section

/-! The backward recursion is also a fixed-count forward loop. A stopped
state is held unchanged through the remaining iterations. The accumulated
lists are stored in chronological generation order. -/
namespace P004.Paper.Synthesis
open Poly

structure State where
  p : Vec
  b : Bool
  rows : List Row
  cuts : List ℕ

def beginAt (L : ℕ) : State := ⟨unit L, side (L-1), [], []⟩

def advance (N : ℕ) (c : ℚ) (s : State) : State :=
  if c < s.p 0 then s else
  if load s.p s.b N ≤ c then s else
  let r := index s.p s.b c N
  ⟨newRow s.p s.b c r, !s.b, s.rows ++ [row N s.p], s.cuts ++ [r]⟩

def runTo (N : ℕ) (c : ℚ) (s : State) : ℕ → State
  | 0 => s
  | f+1 => advance N c (runTo N c s f)

def stage (L : ℕ) (c : ℚ) := runTo (width L) c (beginAt L)

def finish (N : ℕ) (c : ℚ) (s : State) : Trace :=
  ⟨s.rows ++ [row N s.p], s.cuts, decide (c < s.p 0)⟩

theorem runTo_pre (N : ℕ) (c : ℚ) (s : State) (f : ℕ) :
    runTo N c s (f+1) = runTo N c (advance N c s) f := by
  induction f with
  | zero => rfl
  | succ f ih => rw [runTo, ih]; rfl

theorem runTo_fixed (N : ℕ) (c : ℚ) (s : State) (f : ℕ)
    (same : advance N c s = s) : runTo N c s f = s := by
  induction f with
  | zero => rfl
  | succ f ih => rw [runTo,ih,same]

theorem finish_run (N : ℕ) (c : ℚ) (s : State) (f : ℕ) :
    let tr := trace N c f s.p s.b
    finish N c (runTo N c s f) =
      ⟨s.rows ++ tr.rows,s.cuts ++ tr.cuts,tr.over⟩ := by
  induction f generalizing s with
  | zero => simp [runTo,trace,finish]; exact decide_eq_decide.mpr Iff.rfl
  | succ f ih =>
    by_cases h : c < s.p 0
    · rw [runTo_fixed _ _ _ _ (by simp [advance,h])]
      simp [trace,h,finish]
    by_cases g : load s.p s.b N ≤ c
    · rw [runTo_fixed _ _ _ _ (by simp [advance,h,g])]
      simp [trace,h,g,finish]
    rw [runTo_pre,ih]
    simp [trace,advance,h,g]

theorem generate_finish (L : ℕ) (c : ℚ) :
    generate L c = finish (width L) c (stage L c (fuel L)) := by
  rw [stage,finish_run]
  simp [generate,beginAt]

def GoodEntry (c : ℚ) (t : ℕ) (x : ℚ) :=
  ∃ u ≤ t, Grid (c.den*2^u) x ∧ 0 ≤ x ∧ x ≤ 1

structure Inv (L : ℕ) (c : ℚ) (t : ℕ) (s : State) : Prop where
  rowOk : GoodRow s.p (width L)
  support : Stops s.p (L+1+t)
  grid : GridRow (c.den*2^t) s.p
  rows : s.rows.length ≤ t
  cuts : s.cuts.length ≤ t
  entries : ∀ r ∈ s.rows, r.length = width L ∧ ∀ x ∈ r, GoodEntry c t x
  bound : ∀ i ∈ s.cuts, i < width L

variable {L t : ℕ} {c : ℚ} {s : State}

theorem Inv.entries_succ (h : Inv L c t s) :
    ∀ r ∈ s.rows, r.length = width L ∧ ∀ x ∈ r, GoodEntry c (t+1) x := by
  intro r hr
  obtain ⟨len,ok⟩ := h.entries r hr
  refine ⟨len,?_⟩
  intro x hx
  obtain ⟨u,hu,hx'⟩ := ok x hx
  exact ⟨u,by omega,hx'⟩

theorem Inv.extend (h : Inv L c t s) : Inv L c (t+1) s := by
  refine ⟨h.rowOk,fun i hi => h.support i (by omega),?_,
    h.rows.trans (Nat.le_succ _),h.cuts.trans (Nat.le_succ _),h.entries_succ,h.bound⟩
  rw [pow_succ,← mul_assoc]
  exact fun i => (h.grid i).double

theorem Inv.step (h : Inv L c t s) (ht : t < fuel L) :
    Inv L c (t+1) (advance (width L) c s) := by
  unfold advance
  split
  · exact h.extend
  rename_i upper
  split
  · exact h.extend
  rename_i more
  have a := index_pivot h.rowOk (le_of_not_gt upper) (lt_of_not_ge more)
  have room : L+1+t < width L := by unfold width; omega
  have cut := a.lt h.rowOk h.rowOk.stop
  refine ⟨a.goodRow h.rowOk h.support room,a.stops h.support,?_,?_,?_,?_,?_⟩
  · rw [pow_succ,← mul_assoc]
    exact h.grid.next (grid_cost _ _) _ _
  · simp only [List.length_append,List.length_singleton]; exact Nat.succ_le_succ h.rows
  · simp only [List.length_append,List.length_singleton]; exact Nat.succ_le_succ h.cuts
  · intro r hr
    rcases List.mem_append.mp hr with old|new
    · exact h.entries_succ r old
    rw [List.mem_singleton.mp new]
    refine ⟨by simp [row],?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨t,Nat.le_succ _,h.grid i,h.rowOk.pos i,h.rowOk.le_one i⟩
  intro i hi
  rcases List.mem_append.mp hi with old|new
  · exact h.bound i old
  rw [List.mem_singleton.mp new]
  omega

theorem stage_inv (L : ℕ) (c : ℚ) {t : ℕ} (ht : t ≤ fuel L) :
    Inv L c t (stage L c t) := by
  induction t with
  | zero =>
    refine ⟨unit_good (by unfold width; omega),unit_stop L,unit_grid L _,le_rfl,le_rfl,?_,?_⟩
    · exact fun _ h => False.elim (List.not_mem_nil h)
    exact fun _ h => False.elim (List.not_mem_nil h)
  | succ t ih => exact (ih (Nat.le_of_succ_le ht)).step ht

def code (N : ℕ) (s : State) :=
  packWord (many qword (row N s.p)) (packWord [s.b]
    (packWord (many (many qword) s.rows) (many unary s.cuts)))

def wordLen (c : ℚ) (t : ℕ) := 3*(c.den.bits.length+t)+2
def rowLen (N : ℕ) (c : ℚ) (t : ℕ) := N*(2*wordLen c t+2)
def totalLen (N : ℕ) (c : ℚ) (t : ℕ) :=
  2*rowLen N c t + 1 + (2*1+1+(2*(t*(2*rowLen N c t+2))+1+t*(2*N+2)))

theorem GoodEntry.length {x : ℚ} (h : GoodEntry c t x) :
    (qword x).length ≤ wordLen c t := by
  obtain ⟨u,hu,grid,lo,hi⟩ := h
  obtain ⟨a,b⟩ := grid.bitlen lo hi
  rw [qword_length,wordLen]
  omega

theorem Inv.code_len (h : Inv L c t s) :
    (code (width L) s).length ≤ totalLen (width L) c t := by
  have len : ∀ r : Row, r.length = width L → (∀ x ∈ r, GoodEntry c t x) →
      (many qword r).length ≤ rowLen (width L) c t := by
    intro r hr he
    have m := many_length (f:=qword) (l:=r) (d:= wordLen c t) (fun x hx => (he x hx).length)
    rw [hr] at m
    exact m
  have curr := len (row (width L) s.p) (by simp [row]) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨t,le_rfl,h.grid i,h.rowOk.pos i,h.rowOk.le_one i⟩)
  have rs := (many_length (f:=many qword) (l:=s.rows) (d:=rowLen (width L) c t)
    (fun r hr => len r (h.entries r hr).1 (h.entries r hr).2)).trans
      (Nat.mul_le_mul_right _ h.rows)
  have cs := (many_length (f:=unary) (l:=s.cuts) (d:=width L)
    (fun i hi => by simpa [unary] using (h.bound i hi).le)).trans
      (Nat.mul_le_mul_right _ h.cuts)
  simp only [code,pack_length,List.length_singleton,totalLen]
  omega

end P004.Paper.Synthesis
