/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisRun

@[expose] public section

/-! Termination and correctness of all rational-cost tests above the cut-off. -/
namespace P004.Paper.Synthesis
open Finset
variable {p : Vec} {N n r i j k L f : ℕ} {b : Bool} {c : ℚ}

def Room (N f : ℕ) (p : Vec) (b : Bool) (c : ℚ) :=
  1/c^2 + 1/32 < (f:ℚ)/32 ∨
    (Flat p (!b) ∧ 1/c^2 < potential c p N + (f:ℚ)/32)

theorem room_zero (hc : 0 < c) : ¬Room N 0 p b c := by
  intro h
  have u := potential_le p N hc
  have v := potential_nonneg c p N
  unfold Room at h
  push_cast at h
  rcases h with h|h <;> linarith

theorem Room.step (room : Room N (f+1) p b c) (hp : GoodRow p N) (hc : 0 < c)
    (a : Pivot p b c r) : Room N f (newRow p b c r) (!b) c := by
  right
  rw [Bool.not_not]
  refine ⟨a.flat hp.hill,?_⟩
  unfold Room at room
  push_cast at room
  rcases room with start|rest
  · linarith [potential_nonneg c (newRow p b c r) N]
  have := energy_drop hp a (a.lt hp hp.stop) rest.1 hc
  linarith [rest.2]

theorem trace_spec (hp : GoodRow p N) (hs : Stops p n) (hn : n+f < N)
    (hc : 0 < c) (room : Room N f p b c) (other : load p (!b) N ≤ c) :
    Valid N f p c (trace N c f p b) := by
  induction f generalizing p b n with
  | zero => exact False.elim (room_zero hc room)
  | succ f ih =>
    rw [trace]
    by_cases over : c < p 0
    · rw [ite_eq_left over]
      exact valid_over (by omega) over
    rw [ite_eq_right over]
    by_cases stop : load p b N ≤ c
    · rw [ite_eq_left stop]
      exact valid_stop hp stop other
    rw [ite_eq_right stop]
    let r := index p b c N
    have a : Pivot p b c r := index_pivot hp (le_of_not_gt over) (lt_of_not_ge stop)
    have hn' : n < N := by omega
    exact valid_next hp hs hn' a other
      (ih (a.goodRow hp hs hn') (a.stops hs) (by omega)
        (room.step hp hc a) (by rw [Bool.not_not]; exact a.closed hp.hill _))

theorem unit_val (h : L < N) (z : Scores) : val N (unit L) z = z L := by
  unfold val
  rw [sum_eq_single_of_mem L (mem_range.mpr h)]
  · simp [unit]
  intro i _ ne
  simp [unit,ne]

theorem unit_stop (L : ℕ) : Stops (unit L) (L+1) := by
  intro i hi
  simp [unit,show i≠L by omega]

theorem unit_good (h : L < N) : GoodRow (unit L) N := by
  refine ⟨?_,?_,?_,fun i hi => unit_stop _ _ (by omega)⟩
  · intro i; unfold unit; split <;> norm_num
  · simp [Mass,unit,h]
  intro i j k a d
  by_cases eq : j=L
  · simp [unit,eq]
    split <;> split <;> norm_num
  have ne : i≠L ∨ k≠L := by omega
  rcases ne with u|u
  · exact min_le_of_left_le (by simp [unit,u,eq])
  exact min_le_of_right_le (by simp [unit,u,eq])

theorem unit_other (hl : 1 ≤ L) (N : ℕ) : load (unit L) (!side (L-1)) N = 0 := by
  have u (i : ℕ) (hi : i ∈ range N) : rise (unit L) (!side (L-1)) i = 0 := by
    by_cases h : i+1=L
    · have e : L-1=i := by omega
      simp [rise,e]
    have v : 0 ≤ unit L i := by unfold unit; split <;> norm_num
    have : changeAt (unit L) i ≤ 0 := by
      rw [changeAt,sub_nonpos]
      simpa [unit,h] using v
    simp [rise,max_eq_right this]
  rw [load,sum_eq_zero u]
  simp [root,unit,show 0≠L by omega]

theorem base_pos (hl : 1 ≤ L) : 0 < base L := by
  unfold base
  have : 0 < L := hl
  positivity

theorem base_room (hl : 1 ≤ L) (hc : base L ≤ c) :
    Room (width L) (fuel L) (unit L) (side (L-1)) c := by
  left
  have l : (1:ℚ) ≤ L := by exact_mod_cast hl
  have h : 1/c^2 ≤ 1/(base L)^2 := by
    exact one_div_le_one_div_of_le (by have := base_pos hl; positivity)
      (pow_le_pow_left₀ (base_pos hl).le hc 2)
  have eq : 1/(base L)^2 = (64*(L:ℚ))^2 := by rw [base,div_pow,one_pow,one_div_one_div]
  rw [eq] at h
  unfold fuel
  push_cast
  nlinarith

theorem generate_valid (hl : 1 ≤ L) (hc : base L ≤ c) :
    Valid (width L) (fuel L) (unit L) c (generate L c) := by
  have cp := (base_pos hl).trans_le hc
  exact trace_spec (unit_good (by unfold width; omega)) (unit_stop L)
    (by unfold width; omega) cp (base_room hl hc) (by rw [unit_other hl]; exact cp.le)

theorem closed_target {rows : List Row} (hc : Closed N c rows)
    (mem : row N (unit L) ∈ rows) (hn : L < N) :
    Closed N c ((List.replicate L (0:ℚ) ++ [1]) :: rows) := by
  constructor
  · intro t mt
    rcases List.mem_cons.mp mt with rfl|mt
    · simp [show L+1 ≤ N by omega]
      rintro t (⟨_,rfl⟩|rfl) <;> norm_num
    exact hc.1 t mt
  intro w hw b s hs t mt
  rcases List.mem_cons.mp mt with rfl|mt
  · obtain ⟨y,my,hy⟩ := hc.2 w hw b s hs _ mem
    refine ⟨y,List.mem_cons_of_mem _ my,?_⟩
    rw [target_row]
    rwa [row_val,unit_val hn] at hy
  obtain ⟨y,my,hy⟩ := hc.2 w hw b s hs _ mt
  exact ⟨y,List.mem_cons_of_mem _ my,hy⟩

theorem closed_bound {rows : List Row} (hc : Closed N c rows)
    (w : Path) (hw : Legal w) : ∀ p ∈ rows, dot p (scores w) ≤ c*time w := by
  induction w using List.reverseRecOn with
  | nil => intro p _; simp [dot,scores,time]
  | append_singleton v a ih =>
    have hv : Legal v := fun x hx => hw x (by simp [hx])
    have ha := hw a (by simp)
    intro p mp
    obtain ⟨q,mq,ineq⟩ := hc.2 v hv a.1 a.2 ha p mp
    rw [show time (v ++ [a]) = time v + a.2 by simp [time],
      show scores (v ++ [a]) = step (scores v) a.1 a.2 by simp [scores],mul_add]
    exact ineq.trans (add_le_add (ih hv q mq) le_rfl)

theorem generate_spec {L : ℕ} {c : ℚ} (hl : 1 ≤ L) (hc : base L ≤ c) :
    let tr := generate L c
    tr.cuts.length ≤ fuel L ∧ (∀ i ∈ tr.cuts, i < width L) ∧
    (tr.over = true → (c:ℝ) * time (realize (replay tr.cuts)) < scores (realize (replay tr.cuts)) L) ∧
    (tr.over = false → (∀ v, Value L v → v ≤ (c:ℝ)) ∧
      ∀ xs : List ℕ, xs.length ≤ fuel L → Hits L c (realize (replay xs)) →
        Certifies L (output L c xs) ∧ Short L (output L c xs)) := by
  have h := generate_valid hl hc
  have hn : L < width L := by unfold width; omega
  refine ⟨h.hcuts,h.icuts,fun he => ?_,fun he => ?_⟩
  · have gt := h.improves he
    rwa [unit_val hn] at gt
  have close := closed_target (h.closes he) h.mem hn
  constructor
  · intro v hv
    apply hv.2
    rintro x ⟨w,hw,ht,rfl⟩
    have le := closed_bound close w hw _ List.mem_cons_self
    rw [target_row] at le
    exact (div_le_iff₀ ht).mpr le
  intro xs hx hits
  constructor
  · exact ⟨(base_pos hl).trans_le hc,hits,List.mem_cons_self,
      fun p mp => (close.1 p mp).2,close.2⟩
  change (replay xs).length ≤ fuel L + 2 ∧
    ((_ :: (generate L c).rows) : List Row).length ≤ fuel L + 2 ∧ _
  rw [replay_length,List.length_cons]
  exact ⟨by omega,Nat.succ_le_succ h.hrows,fun p mp => (close.1 p mp).1⟩

end P004.Paper.Synthesis
