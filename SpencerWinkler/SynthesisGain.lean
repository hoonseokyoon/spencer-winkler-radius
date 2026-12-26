/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisPivot

@[expose] public section

/-! Optimizing a single real segment via monotonicity of the gaps in
each parity class. The first strictly positive slope chooses a pivot.
For shorter segments one common scale dominates every edge contribution:
use the gap at the last rising edge of this parity. -/
namespace P004.Paper.Synthesis
open Finset
open Fluid (Ordered gap)
noncomputable section

def val (N : ℕ) (p : Vec) (z : Scores) :=
  ∑ i ∈ range N, (p i:ℝ) * z i

def term (p : Vec) (b : Bool) (z : Scores) (s : ℝ) (i : ℕ) :=
  (changeAt p i:ℝ) * flow z b s (i+1)

variable {p : Vec} {N n r i j k : ℕ} {b : Bool} {c : ℚ}
variable {z : Scores} {s : ℝ}

theorem term_on (h : side i = b) (p : Vec) (z : Scores) (s : ℝ) :
    term p b z s i = (changeAt p i:ℝ) * min s (gap z i) := by
  unfold side at h
  simp [term,flow,h,gap]

theorem term_off (h : side i ≠ b) (p : Vec) (z : Scores) (s : ℝ) :
    term p b z s i = 0 := by
  unfold side at h
  simp [term,flow,h]

theorem gap_side (o : Ordered z) (h : side i = side j) (le : i ≤ j) :
    gap z j ≤ gap z i := by
  have par : i%2=j%2 := by
    have iff' : (i%2=1 ↔ j%2=1) := by
      have := Bool.eq_iff_iff.mp h
      simpa [side] using this
    omega
  let k := (j-i)/2
  have eq : j=i+2*k := by dsimp [k]; omega
  rw [eq]
  clear eq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show i+2*(k+1)=i+2*k+2 by omega]
    exact (o _).2.trans ih

theorem val_step (hp : GoodRow p N) (z : Scores) (b : Bool) (s : ℝ) :
    val N p (step z b s) - val N p z =
      (root p b:ℝ) * s + ∑ i ∈ range N, term p b z s i := by
  let f := fun i => (p i:ℝ) * flow z b s i
  have point (i : ℕ) :
      (p i:ℝ) * step z b s i - (p i:ℝ) * z i =
        term p b z s i - (f (i+1) - f i) := by
    simp only [term,changeAt,Rat.cast_sub,step,f]
    ring
  unfold val
  rw [← sum_sub_distrib]
  simp only [point, sum_sub_distrib (f:=term p b z s) (g:=fun i => f (i+1) - f i),
    sum_range_sub]
  have hN : f N = 0 := by simp [f, hp.stop N le_rfl]
  have h0 : f 0 = (root p b:ℝ) * s := by cases b <;> simp [root,f,flow]
  rw [h0,hN]
  ring

theorem val_new (a : Pivot p b c r) (hp : GoodRow p N)
    (hs : Stops p n) (hn : n < N) (z : Scores) :
    val N (newRow p b c r) z - val N p z =
      ∑ i ∈ range N, (send p b c r i:ℝ) * (2 * gap z i) := by
  let f := fun i => (back (send p b c r) i:ℝ) * z i
  have point (i : ℕ) :
      (newRow p b c r i:ℝ) * z i - (p i:ℝ) * z i =
        (send p b c r i:ℝ) * (2 * gap z i) + (f (i+1)-f i) := by
    have h : back (send p b c r) (i+1) = send p b c r i := rfl
    simp only [newRow,Rat.cast_sub,Rat.cast_add,gap,f,h]
    ring
  have hN : f N = 0 := by
    cases N with
    | zero => omega
    | succ N => simp [f, back, a.send_stop hp hs (show n ≤ N by omega)]
  have h0 : f 0 = 0 := by simp [f,back]
  unfold val
  rw [← sum_sub_distrib]
  simp only [point, sum_add_distrib, sum_range_sub, hN, h0, sub_zero, add_zero]

theorem sum_head (f : ℕ → ℝ) (hr : r < N) :
    ∑ i ∈ range N, f i =
      (∑ i ∈ range r, f i) + f r + ∑ i ∈ range N \ range (r+1), f i := by
  rw [← sum_range_succ, add_comm, sum_sdiff (range_mono hr)]

theorem Pivot.tight (a : Pivot p b c r) (hp : GoodRow p N)
    (hs : Stops p n) (hn : n < N) (o : Ordered z) :
    val N p (step z b (gap z r)) - (c:ℝ) * gap z r = val N (newRow p b c r) z := by
  let d := gap z r
  have hr : r < N := by have := a.lt hp hs; omega
  have prev (i : ℕ) (hi : i ∈ range r) :
      term p b z d i - (send p b c r i:ℝ) * (2 * gap z i) = (rise p b i:ℝ)*d := by
    have lt := mem_range.mp hi
    by_cases h : side i = b
    · have le : d ≤ gap z i := gap_side o (h.trans a.info.1.symm) lt.le
      rw [term_on h, min_eq_left le]
      simp [send,rise,h,lt,max_eq_left (a.before hp.hill lt.le)]
    simp [term_off h,send_ne h,rise,h]
  have next (i : ℕ) (hi : i ∈ range N \ range (r+1)) :
      term p b z d i - (send p b c r i:ℝ) * (2 * gap z i) = 0 := by
    have gt : r < i := by simp at hi; omega
    by_cases h : side i = b
    · have le : gap z i ≤ d := gap_side o (a.info.1.trans h.symm) gt.le
      rw [term_on h, min_eq_right le]
      simp only [send,h,show ¬ i<r by omega,gt.ne',↓reduceIte,Rat.cast_div,Rat.cast_ofNat]
      ring
    simp [term_off h,send_ne h]
  have pivot : term p b z d r - (send p b c r r:ℝ) * (2 * gap z r) =
      ((c:ℝ) - load p b r)*d := by
    have h := a.info.1
    rw [term_on h, show gap z r=d from rfl, min_self]
    simp only [send,h,lt_self_iff_false,↓reduceIte,load_succ,rise,
      max_eq_left (a.before hp.hill le_rfl),Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_add]
    ring
  have eq := sum_head (fun i => term p b z d i - (send p b c r i:ℝ) * (2 * gap z i)) hr
  rw [sum_congr rfl prev,pivot,sum_eq_zero next,sum_sub_distrib,← val_new a hp hs hn] at eq
  have ht : (load p b r:ℝ) = root p b + ∑ i ∈ range r, (rise p b i:ℝ) := by
    simp [load]
  rw [← sum_mul, ← sub_eq_iff_eq_add'.mpr ht] at eq
  have v := val_step hp z b d
  change val N p (step z b d) - (c:ℝ) * d = _
  linarith only [eq,v]

end
end P004.Paper.Synthesis
