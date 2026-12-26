/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.FluidSlope
public import SpencerWinkler.Consequences
public import SpencerWinkler.ValueBounds

@[expose] public section

/-! Rational dual rows and the single pivot that can improve a row.
A row is an eventually zero function. Edges use the index of the left vertex. -/
namespace P004.Paper.Synthesis
open Finset
abbrev Vec := ℕ → ℚ

def side (i : ℕ) := decide (i%2 = 1)
def changeAt (p : Vec) (i : ℕ) := p (i+1) - p i
def rise (p : Vec) (b : Bool) (i : ℕ) :=
  if side i = b then max (changeAt p i) 0 else 0
def root (p : Vec) (b : Bool) := if b then p 0 else 0
def load (p : Vec) (b : Bool) (r : ℕ) :=
  root p b + ∑ i ∈ range r, rise p b i

def Hill (p : Vec) := ∀ i j k, i ≤ j → j ≤ k → min (p i) (p k) ≤ p j
def Stops (p : Vec) (n : ℕ) := ∀ i, n ≤ i → p i = 0
def Mass (p : Vec) (N : ℕ) := ∑ i ∈ range N, p i
def Flat (p : Vec) (b : Bool) := ∀ i, side i = b → p i ≤ p (i+1)

structure GoodRow (p : Vec) (N : ℕ) : Prop where
  pos : ∀ i, 0 ≤ p i
  mass : Mass p N = 1
  hill : Hill p
  stop : Stops p N

structure Pivot (p : Vec) (b : Bool) (c : ℚ) (r : ℕ) : Prop where
  prev : load p b r ≤ c
  good : c < load p b (r+1)

/-- The quantity moved from vertex i+1 to i. -/
def send (p : Vec) (b : Bool) (c : ℚ) (r i : ℕ) : ℚ :=
  if side i = b then
    if i < r then 0 else
    if i = r then (load p b (r+1) - c)/2 else changeAt p i / 2
  else 0

def back (u : Vec) : Vec
  | 0 => 0
  | i+1 => u i

def newRow (p : Vec) (b : Bool) (c : ℚ) (r : ℕ) : Vec :=
  let u := send p b c r
  fun i => p i + u i - back u i

variable {p : Vec} {N n r i j k : ℕ} {b : Bool} {c : ℚ}

theorem side_succ (i : ℕ) : side (i+1) = !side i := by
  unfold side; apply Bool.eq_iff_iff.mpr; simp; omega

theorem load_succ (p : Vec) (b : Bool) (i : ℕ) :
    load p b (i+1) = load p b i + rise p b i := by
  simp [load, sum_range_succ, add_assoc]

theorem rise_nn (p : Vec) (b : Bool) (i : ℕ) : 0 ≤ rise p b i := by
  unfold rise
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem load_mono (p : Vec) (b : Bool) : Monotone (load p b) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [load_succ]
  exact le_add_of_nonneg_right (rise_nn _ _ _)

theorem pivot_exists (h : root p b ≤ c) (u : c < load p b N) :
    ∃ r < N, Pivot p b c r := by
  induction N with
  | zero => simp [load] at u; exact False.elim (h.not_gt u)
  | succ n ih =>
    by_cases v : load p b n ≤ c
    · exact ⟨n, Nat.lt_succ_self _, v,u⟩
    obtain ⟨r,hr,hh⟩ := ih (lt_of_not_ge v)
    exact ⟨r,by omega,hh⟩

theorem Pivot.info (a : Pivot p b c r) :
    side r = b ∧ p r < p (r+1) ∧
    0 < load p b (r+1) - c ∧ load p b (r+1) - c ≤ changeAt p r := by
  have x := a.good
  have y := a.prev
  rw [load_succ] at x ⊢
  unfold rise changeAt at x ⊢
  split at x
  · rename_i h
    rw [ite_eq_left h]
    have lt : 0 < p (r+1) - p r := by
      by_contra! he
      rw [max_eq_right he] at x
      linarith
    rw [max_eq_left lt.le] at x ⊢
    exact ⟨h,by linarith,by linarith,by linarith⟩
  · linarith

theorem hill_up (h : Hill p) (gt : p r < p (r+1)) (le : i ≤ r) :
    p i ≤ p (i+1) := by
  by_cases eq : i = r
  · subst i; exact gt.le
  have hi := h i r (r+1) le (by omega)
  have il := h i (i+1) (r+1) (by omega) (by omega)
  have : p i ≤ p r := (min_le_iff.mp hi).resolve_right gt.not_ge
  rwa [min_eq_left (this.trans gt.le)] at il

theorem Pivot.load_le (a : Pivot p b c r) (hp : GoodRow p N) :
    load p b (r+1) ≤ p (r+1) := by
  have u (j : ℕ) (hj : j ≤ r+1) : load p b j ≤ p j := by
    induction j with
    | zero => cases b <;> simp [load,root,hp.pos]
    | succ j ih =>
      have ch := hill_up hp.hill a.info.2.1 (show j ≤ r by omega)
      have y := ih (by omega)
      rw [load_succ, rise, changeAt, max_eq_left (sub_nonneg.mpr ch)]
      split <;> linarith
  exact u _ le_rfl

theorem send_ne (h : side i ≠ b) : send p b c r i = 0 := by simp [send,h]

theorem back_zero (h : side i = b) : back (send p b c r) i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [side_succ] at h
    exact send_ne (by rw [← h]; simp)

theorem new_pair (h : side i = b) :
    newRow p b c r i = p i + send p b c r i ∧
    newRow p b c r (i+1) = p (i+1) - send p b c r i := by
  have a : side (i+1) ≠ b := by rw [side_succ,h]; simp
  simp only [newRow, back_zero h, send_ne a, add_zero, sub_zero]
  exact ⟨True.intro,rfl⟩

theorem Pivot.between (a : Pivot p b c r) (i : ℕ) :
    (0 ≤ send p b c r i ∧ 2*send p b c r i ≤ changeAt p i) ∨
    (send p b c r i ≤ 0 ∧ changeAt p i ≤ 2*send p b c r i) := by
  obtain ⟨_,_,h,g⟩ := a.info
  unfold send
  split
  · split
    · rcases le_total 0 (changeAt p i) with le|le
      · left; simp [le]
      · right; simp [le]
    split
    · rename_i eq; subst i; left; constructor <;> linarith
    rcases le_total 0 (changeAt p i) with le|le
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  rcases le_total 0 (changeAt p i) with le|le
  · left; simp [le]
  · right; simp [le]

theorem Pivot.pair (a : Pivot p b c r) (h : side i = b) :
    let q := newRow p b c r
    (p i ≤ q i ∧ q i ≤ q (i+1) ∧ q (i+1) ≤ p (i+1)) ∨
    (p (i+1) ≤ q (i+1) ∧ q (i+1) ≤ q i ∧ q i ≤ p i) := by
  obtain ⟨x,y⟩ := new_pair (p:=p) (c:=c) (r:=r) h
  dsimp only
  rw [x,y]
  have u := a.between i
  unfold changeAt at u
  rcases u with u|u
  · left; constructor; linarith; constructor <;> linarith
  · right; constructor; linarith; constructor <;> linarith

end P004.Paper.Synthesis
