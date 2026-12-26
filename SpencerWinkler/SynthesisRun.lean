/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisBound
public import SpencerWinkler.SynthesisEnergy
public import SpencerWinkler.SynthesisReplay

@[expose] public section

/-! A deterministic test at any rational cost at or above the prescribed
starting value. No termination or successful test is assumed. -/
namespace P004.Paper.Synthesis
open Finset
def row (N : ℕ) (p : Vec) : Row := (List.range N).map p
def unit (L : ℕ) : Vec := fun i => if i=L then 1 else 0
def fuel (L : ℕ) : ℕ := 72 * (64*L)^2
def width (L : ℕ) : ℕ := L+1+(fuel L+2)
def base (L : ℕ) : ℚ := 1 / (64*(L:ℚ))
def index (p : Vec) (b : Bool) (c : ℚ) (N : ℕ) := Nat.findGreatest (fun r => load p b r ≤ c) N
structure Trace where
  rows : List Row
  cuts : List ℕ
  over : Bool
def trace (N : ℕ) (c : ℚ) : ℕ → Vec → Bool → Trace
  | 0,p,_ => ⟨[row N p],[],decide (c < p 0)⟩
  | f+1,p,b =>
    if c < p 0 then ⟨[row N p],[],true⟩ else
    if load p b N ≤ c then ⟨[row N p],[],false⟩ else
    let r := index p b c N
    let prev := trace N c f (newRow p b c r) (!b)
    ⟨row N p :: prev.rows, r :: prev.cuts, prev.over⟩
def generate (L : ℕ) (c : ℚ) := trace (width L) c (fuel L) (unit L) (side (L-1))
def output (L : ℕ) (c : ℚ) (xs : List ℕ) : Certificate :=
  ⟨c,replay xs,(List.replicate L (0:ℚ) ++ [1]) :: (generate L c).rows⟩

variable {p : Vec} {N n r i j k L f : ℕ} {b : Bool} {c : ℚ}

theorem index_pivot (hp : GoodRow p N) (h : p 0 ≤ c)
    (gt : c < load p b N) : Pivot p b c (index p b c N) := by
  have start : load p b 0 ≤ c := by
    cases b <;> simp [load,root,h,(hp.pos 0).trans h]
  let F := fun i => load p b i ≤ c
  have low : F (index p b c N) := Nat.findGreatest_spec (Nat.zero_le _) start
  have lt : index p b c N < N := by
    by_contra! ge
    exact gt.not_ge ((load_mono _ _ ge).trans low)
  exact ⟨low, lt_of_not_ge (Nat.findGreatest_is_greatest
    (Nat.lt_succ_self (Nat.findGreatest F N)) lt)⟩

theorem row_val (N : ℕ) (p : Vec) (z : Scores) : dot (row N p) z = val N p z := by
  simp only [dot,row,List.length_map,List.length_range,val]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  simp [List.getD,h]

theorem row_good (hp : GoodRow p N) :
    (row N p).length ≤ N ∧ (row N p).sum = 1 ∧ ∀ t ∈ row N p, 0 ≤ t := by
  refine ⟨by simp [row],?_,?_⟩
  · have aux (n : ℕ) : (row n p).sum = Mass p n := by
      induction n with
      | zero => simp [row,Mass]
      | succ n ih =>
        unfold row Mass at ih ⊢
        rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]
        simp
    exact (aux N).trans hp.mass
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  exact hp.pos j

def Closed (N : ℕ) (c : ℚ) (rows : List Row) : Prop :=
  (∀ p ∈ rows, p.length ≤ N ∧ p.sum = 1 ∧ ∀ t ∈ p, 0 ≤ t) ∧
  ∀ w : Path, Legal w → ∀ b : Bool, ∀ s : ℝ, 0 ≤ s →
    ∀ p ∈ rows, ∃ q ∈ rows, dot p (step (scores w) b s) ≤ dot q (scores w) + c*s

structure Valid (N f : ℕ) (p : Vec) (c : ℚ) (tr : Trace) : Prop where
  hcuts : tr.cuts.length ≤ f
  icuts : ∀ i ∈ tr.cuts, i < N
  hrows : tr.rows.length ≤ f+1
  mem : row N p ∈ tr.rows
  improves : tr.over = true →
    (c:ℝ) * time (realize (replay tr.cuts)) < val N p (scores (realize (replay tr.cuts)))
  closes : tr.over = false → Closed N c tr.rows

theorem opposite {x : Bool} (ne : x ≠ b) : x = !b := by
  cases x <;> cases b <;> simp_all

theorem valid_stop (hp : GoodRow p N) (u : load p b N ≤ c)
    (v : load p (!b) N ≤ c) : Valid N f p c ⟨[row N p],[],false⟩ := by
  refine ⟨by simp,by simp,by simp,by simp,by simp,fun _ => ?_⟩
  constructor
  · simpa using row_good hp
  intro w hw a s hs y hy
  have eq := List.mem_singleton.mp hy
  subst y
  refine ⟨row N p,by simp,?_⟩
  rw [row_val,row_val]
  apply load_safe hp _ (Fluid.ordered hw) hs
  by_cases h : a=b
  · exact h.symm ▸ u
  rw [opposite h]
  exact v

theorem valid_over (hN : 0 < N) (gt : c < p 0) :
    Valid N f p c ⟨[row N p],[],true⟩ := by
  refine ⟨by simp,by simp,by simp,by simp,fun _ => ?_,by simp⟩
  change (c:ℝ) * time (realize (replay [])) < val N p (scores (realize (replay [])))
  have e : val N p (scores (realize (replay []))) = p 0 := by
    unfold val
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hN)]
    · simp [replay,realize,scores,step,flow]
    intro i _ hi
    cases i with
    | zero => contradiction
    | succ i => simp [replay,realize,scores,step,flow]
  rw [e]
  simpa [time,replay,realize] using (show (c:ℝ) < p 0 by exact_mod_cast gt)

theorem valid_next {tr : Trace} (hp : GoodRow p N) (hs : Stops p n) (hn : n < N)
    (a : Pivot p b c r) (v : load p (!b) N ≤ c)
    (prev : Valid N f (newRow p b c r) c tr) :
    Valid N (f+1) p c ⟨row N p :: tr.rows, r :: tr.cuts, tr.over⟩ := by
  have hr : r < N := by have := a.lt hp hp.stop; omega
  refine ⟨List.length_cons .. ▸ ?_,?_,?_,by simp,?_,?_⟩
  · exact Nat.succ_le_succ prev.hcuts
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hr
    exact prev.icuts i hi
  · exact Nat.succ_le_succ prev.hrows
  · intro h
    let w := realize (replay tr.cuts)
    let g := Fluid.gap (scores w) r
    have h₁ : (c:ℝ)*time w < val N (newRow p b c r) (scores w) := prev.improves h
    have h₂ : val N p (step (scores w) b g) - (c:ℝ)*g = val N (newRow p b c r) (scores w) :=
      a.tight hp hs hn (Fluid.ordered (replay_legal tr.cuts))
    change (c:ℝ) * time (realize (replay (r::tr.cuts))) <
      val N p (scores (realize (replay (r::tr.cuts))))
    rw [replay_cons,a.info.1]
    change (c:ℝ)*time (w ++ [(b,g)]) < val N p (scores (w ++ [(b,g)]))
    rw [show time (w ++ [(b,g)]) = time w + g by simp [time],
      show scores (w ++ [(b,g)]) = step (scores w) b g by simp [scores]]
    linarith only [h₁,h₂]
  intro h
  obtain ⟨hgood,hclose⟩ := prev.closes h
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact row_good hp
    exact hgood y hy
  intro w hw x s hss y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · by_cases eq : x=b
    · subst x
      rcases a.bound hp hs hn (Fluid.ordered hw) hss with u|u
      · exact ⟨row N p,by simp,by rwa [row_val,row_val]⟩
      exact ⟨_,List.mem_cons_of_mem _ prev.mem,by rwa [row_val,row_val]⟩
    refine ⟨row N p,by simp,?_⟩
    rw [row_val,row_val,opposite eq]
    exact load_safe hp v (Fluid.ordered hw) hss
  obtain ⟨q,m,le⟩ := hclose w hw x s hss y hy
  exact ⟨q,List.mem_cons_of_mem _ m,le⟩

end P004.Paper.Synthesis
