/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.RunMetric

@[expose] public section

/-! The supremum exists independently of attainment or any algorithm. -/
namespace P004.Paper.Transfer
noncomputable section

theorem state_nonneg {w : Path} (hw : Legal w) (i : ℕ) : 0 ≤ state 0 w i := by
  induction w using List.reverseRecOn generalizing i with
  | nil => exact le_rfl
  | append_singleton w a ih =>
    have hp : Legal w := fun x hx => hw x (by simp [hx])
    have s := hw a (by simp)
    rw [app]
    have t := (pos_edge (sorted hp 0) s a.1 i (Or.inl rfl)).1
    have m : edge 0 (state 0 w) a.1 a.2 (i+1) ≤ state 0 w i := by
      rw [edge,ite_eq_right (Nat.succ_ne_zero _)]
      split
      · exact min_le_of_right_le (by linarith [ih hp i, ih hp (i+1)])
      · exact ih hp i
    unfold shift
    linarith

theorem ordered_scores {w : Path} (hw : Legal w) : Antitone (state 0 w) :=
  antitone_nat_of_succ_le (fun i => sorted hw 0 i (Or.inl rfl))

theorem total_bounds {w : Path} (hw : Legal w) (m : ℕ) :
    total (state 0 w) m ≤ time w ∧
    2 * total (state 0 w) m - state 0 w 0 ≤ time w := by
  induction w using List.reverseRecOn with
  | nil => simp [total,time,state]
  | append_singleton w a ih =>
    have hp : Legal w := fun x hx => hw x (by simp [hx])
    have s := hw a (by simp)
    have ea := (pos_edge (sorted hp 0) s a.1 m (Or.inl rfl)).1
    have eb := (pos_edge (sorted hp 0) s a.1 0 (Or.inl rfl)).2
    have ec : edge 0 (state 0 w) a.1 a.2 0 + edge 0 (state 0 w) a.1 a.2 1 ≤ a.2 := by
      cases a.1 <;> simp [edge]
    rw [app,total_shift,show time (w ++ [a]) = time w + a.2 by simp [time]]
    unfold shift
    exact ⟨by linarith [(ih hp).1],by linarith [(ih hp).2]⟩

theorem optimal_cap {w : Path} (hw : Legal w) (L : ℕ) :
    (2*(L:ℝ)+1) * scores w L ≤ time w := by
  have u : (L:ℝ) * state 0 w L + state 0 w 0 ≤ total (state 0 w) (L+1) := by
    have t := Finset.sum_le_sum (s:=Finset.range L)
      (f:=fun _ => state 0 w L) (g:=fun i => state 0 w (i+1))
      (fun i hi => ordered_scores hw (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at t
    unfold total
    rw [Finset.sum_range_succ']
    exact add_le_add_left t _
  have t := (total_bounds hw (L+1)).2
  have p := ordered_scores hw (Nat.zero_le L)
  rw [← state_zero]
  linarith

theorem value_exists (L : ℕ) : ∃ v : ℝ, Value L v := by
  let S := {x : ℝ | ∃ w : Path, Legal w ∧ 0 < time w ∧ x = scores w L / time w}
  have a : S.Nonempty := by
    refine ⟨_,unitPath [true],unit_legal _,?_,rfl⟩
    rw [unit_time]; simp
  have b : BddAbove S := by
    refine ⟨1,?_⟩
    rintro x ⟨w,hw,ht,rfl⟩
    rw [div_le_iff₀ ht,one_mul]
    have z := state_nonneg hw L
    rw [state_zero] at z
    nlinarith [optimal_cap hw L,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) z]
  exact ⟨sSup S,isLUB_csSup a b⟩

variable {L : ℕ} {v : ℝ}

theorem value_cap (hv : Value L v) : v ≤ 1 / (2*(L:ℝ)+1) := by
  apply hv.2
  rintro x ⟨w,hw,ht,rfl⟩
  have p : 0 < 2*(L:ℝ)+1 := by positivity
  rw [div_le_div_iff₀ ht p, one_mul, mul_comm]
  exact optimal_cap hw L

theorem value_nonneg (hv : Value L v) : 0 ≤ v := by
  let w := unitPath [true]
  have t : 0 < time w := by unfold w; rw [unit_time]; simp
  have z := state_nonneg (unit_legal [true]) L
  rw [state_zero] at z
  exact (div_nonneg z t.le).trans (hv.1 ⟨w,unit_legal _,t,rfl⟩)

theorem half_pos (hl : 1 ≤ L) (hv : Value L v) : 0 < (1-v)/2 := by
  have l : (1:ℝ) ≤ L := by exact_mod_cast hl
  have t := (div_lt_self (show (0:ℝ)<1 by norm_num) (show (1:ℝ) < 2*L+1 by linarith))
  linarith [value_cap hv]

theorem value_bound (hv : Value L v) {u : List Bool} :
    scores (unitPath u) L ≤ v * u.length := by
  by_cases t : u = []
  · simp [t,scores,unitPath]
  have ht : 0 < time (unitPath u) := by rw [unit_time]; exact_mod_cast List.length_pos_iff.mpr t
  have b := (div_le_iff₀ ht).mp (hv.1 ⟨_,unit_legal u,ht,rfl⟩)
  rw [unit_time] at b
  exact b

end
end P004.Paper.Transfer
