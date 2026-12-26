/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.ValueBounds

@[expose] public section

/-! A constructive lower bound for every rank. The attack follows a
    discrete heat equation. To control its duration and the target level
    we telescope the integrated spatial gradients, avoiding infinite sums. -/
namespace P004.Paper
open Transfer

namespace Heat
noncomputable section

/-- Boundary temperature is one. The initial interior is zero. -/
def u : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 1
  | k+1, i+1 => (u k i + 2*u k (i+1) + u k (i+2))/4

@[simp] theorem boundary (k : ℕ) : u k 0 = 1 := by
  cases k <;> simp [u]

theorem range_u (k i : ℕ) : 0 ≤ u k i ∧ u k i ≤ 1 := by
  induction k generalizing i with
  | zero => simp [u]; split <;> norm_num
  | succ k ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [u]
      constructor <;> linarith [ih i, ih (i+1), ih (i+2)]

theorem warming (i : ℕ) : Monotone (fun k => u k i) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i =>
      rw [show u 0 (i+1) = 0 by simp [u]]
      exact (range_u _ _).1
  | succ k ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [u, u.eq_3 (k+1) i]
      linarith [ih i, ih (i+1), ih (i+2)]

theorem gradient (k i : ℕ) : u k i - u k (i+1) ≤ 1 - u k 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : u k (i+1) ≤ u (k+1) (i+1) := warming _ (Nat.le_succ _)
    rw [u] at h
    linarith

/-- Integrated temperature and integrated outward heat flux. -/
def Q (k i : ℕ) : ℝ := ∑ r ∈ Finset.range k, u r i
def flux (k i : ℕ) : ℝ := Q k i - Q k (i+1)

@[simp] theorem Q_zero (k : ℕ) : Q k 0 = k := by simp [Q]

theorem Q_next (k i : ℕ) : Q (k+1) i = Q k i + u k i := by
  simp [Q, Finset.sum_range_succ]

theorem Q_bounds (k i : ℕ) : 0 ≤ Q k i ∧ Q k i ≤ k * u k i := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => (range_u _ _).1
  have h := Finset.sum_le_sum (s := Finset.range k)
    (f := fun r => u r i) (g := fun _ => u k i) fun r hr =>
      warming i (Finset.mem_range.mp hr).le
  simpa [Q] using h

theorem flux_balance (k i : ℕ) : flux k i - flux k (i+1) = 4*u k (i+1) := by
  induction k with
  | zero => simp [flux, Q, u]
  | succ k ih =>
    simp only [flux, Q_next] at ih ⊢
    rw [u]
    linarith

theorem flux_loss (k i d : ℕ) : flux k i ≤ flux k (i+d) + 4*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith [flux_balance k (i+d), (range_u k (i+d+1)).2]

theorem cost_sum (k a : ℕ) : (a:ℝ) * flux k 0 ≤ Q k 0 - Q k a + 2*(a:ℝ)^2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := flux_loss k 0 a
    rw [Nat.zero_add] at h
    unfold flux at h ih ⊢
    rw [Nat.cast_succ]
    linarith

theorem target_sum (k a m : ℕ) :
    Q k 0 - Q k a ≤ Q k m - Q k (m+a) + 4*(m:ℝ)*a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := flux_loss k a m
    rw [Nat.add_comm a m] at h
    unfold flux at h
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith

theorem cost (m : ℕ) (hm : 1 ≤ m) : flux (8*m^2) 0 ≤ 8*m := by
  have h := cost_sum (8*m^2) (2*m)
  rw [Q_zero] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*m from by positivity)
  linarith [(Q_bounds (8*m^2) (2*m)).1]

theorem target (m : ℕ) (hm : 1 ≤ m) : 1/4 ≤ u (8*m^2) m := by
  have h := target_sum (8*m^2) m m
  have t := (Q_bounds (8*m^2) m).2
  rw [Q_zero] at h
  push_cast at h t
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*(m:ℝ)^2 from by positivity)
  linarith [(Q_bounds (8*m^2) (m+m)).1]

def level (k : ℕ) (z : Scores) : Prop :=
  ∀ i : ℕ, z (2*i) = u k i ∧ z (2*i+1) = u k i

def duration (k : ℕ) := (1-u k 1)/2

theorem duration_nonneg (k : ℕ) : 0 ≤ duration k :=
  div_nonneg (sub_nonneg.mpr (range_u k 1).2) (by norm_num)

theorem meet {z : Scores} {i : ℕ} {b : Bool} {s : ℝ}
    (ha : decide (i%2 = 1) = b) (h : z i - z (i+1) ≤ 2*s) :
    shift 0 z b s i = (z i + z (i+1))/2 ∧
    shift 0 z b s (i+1) = (z i + z (i+1))/2 := by
  rw [left_value ha, right_value ha (Nat.succ_ne_zero _),
    ite_eq_right (Nat.succ_ne_zero _)]
  exact ⟨max_eq_right (by linarith), min_eq_right (by linarith)⟩

theorem seed :
    level 0 (state 0 [(true,2), (false,1)]) := by
  let z : Scores := fun _ => 0
  have closed (i : ℕ) : shift 0 z true 2 (i+1) = 0 := by
    simp [shift, edge, z]
  intro i
  change shift 0 (shift 0 z true 2) false 1 (2*i) = _ ∧
    shift 0 (shift 0 z true 2) false 1 (2*i+1) = _
  have init : shift 0 z true 2 0 = 2 := by simp [first_value, z]
  have bound : shift 0 z true 2 (2*i) - shift 0 z true 2 (2*i+1) ≤ 2 * 1 := by
    cases i with
    | zero => rw [Nat.mul_zero, init, closed]; norm_num
    | succ i => rw [Nat.mul_succ, closed, closed]; norm_num
  have p := meet (b := false) (by simp) bound
  rw [p.1,p.2,closed]
  cases i with
  | zero => rw [Nat.mul_zero,init]; norm_num
  | succ i => rw [Nat.mul_succ, closed]; simp [u]

theorem cycle {k : ℕ} {z : Scores} (hz : level k z) :
    level (k+1) (shift 0 (shift 0 z true (duration k)) false (duration k)) := by
  let y := shift 0 z true (duration k)
  have y₀ : y 0 = 1 + duration k := by
    have h : z 0 = 1 := by simpa using (hz 0).1
    rw [show y 0 = z 0 + duration k from first_value _ _ _, h]
  have R (i : ℕ) :
      y (2*i+1) = (u k i + u k (i+1))/2 ∧
      y (2*(i+1)) = (u k i + u k (i+1))/2 := by
    have b : z (2*i+1) - z (2*i+1+1) ≤ 2 * duration k := by
      rw [(hz i).2, show 2*i+1+1 = 2*(i+1) by omega, (hz (i+1)).1]
      unfold duration
      linarith [gradient k i]
    have h := meet (b := true) (by simp) b
    rw [(hz i).2, show 2*i+1+1 = 2*(i+1) by omega, (hz (i+1)).1] at h
    exact h
  have next (i : ℕ) : y (2*i) - y (2*i+1) ≤ 2*duration k ∧
      (y (2*i) + y (2*i+1))/2 = u (k+1) i := by
    cases i with
    | zero =>
      rw [Nat.mul_zero, y₀, (R 0).1, boundary, boundary]
      unfold duration
      constructor <;> linarith
    | succ i =>
      rw [(R i).2, (R (i+1)).1, u.eq_3]
      unfold duration
      constructor <;> linarith [gradient k i, gradient k (i+1)]
  intro i
  have p := meet (b := false) (by simp) (next i).1
  rw [(next i).2] at p
  exact p

theorem construct (k : ℕ) :
    ∃ w : Path, Legal w ∧ w.length = 2+2*k ∧ 0 < time w ∧
      time w = 3 + flux k 0 ∧ level k (state 0 w) := by
  induction k with
  | zero =>
    refine ⟨[(true,2),(false,1)], ?_, rfl, ?_, ?_, seed⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> norm_num
    · norm_num [time]
    · norm_num [time,flux,Q]
  | succ k ih =>
    obtain ⟨w, hw, len, pos, costw, heatw⟩ := ih
    let d := duration k
    have nn : 0 ≤ d := duration_nonneg k
    have tm : time ((w ++ [(true,d)]) ++ [(false,d)]) = time w + d + d := by
      simp [time, add_assoc]
    refine ⟨(w ++ [(true,d)]) ++ [(false,d)], ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with (h | rfl) | rfl
      · exact hw a h
      · exact nn
      · exact nn
    · simp [len]; omega
    · rw [tm]; linarith
    · rw [tm, costw]
      simp only [d, duration, flux, Q_next, boundary]
      ring
    · rw [app, app]
      exact cycle heatw

theorem attack {L : ℕ} (hl : 2 ≤ L) :
    ∃ w : Path, Legal w ∧ w.length = 2+16*(L/2)^2 ∧ 0 < time w ∧
      time w ≤ 3+8*((L/2 : ℕ) : ℝ) ∧ 1/4 ≤ scores w L := by
  let m := L/2
  have hm : 1 ≤ m := by unfold m; omega
  obtain ⟨w, hw, len, pos, costw, heatw⟩ := construct (8*m^2)
  refine ⟨w, hw, ?_, pos, costw.le.trans (add_le_add_right (cost m hm) 3), ?_⟩
  · rw [len]
    unfold m
    ring
  · rw [← state_zero]
    apply (target m hm).trans
    have idx : L = 2*m ∨ L = 2*m+1 := by unfold m; omega
    rcases idx with even | odd
    · exact le_of_eq (by rw [even]; exact (heatw m).1.symm)
    · exact le_of_eq (by rw [odd]; exact (heatw m).2.symm)

end
end Heat

theorem heat_lower {L : ℕ} {v : ℝ} (hl : 2 ≤ L) (hv : Value L v) :
    1 / (12+32*((L/2 : ℕ) : ℝ)) ≤ v := by
  obtain ⟨w, hw, _, ht, timew, h⟩ := Heat.attack hl
  apply le_trans _ (hv.1 ⟨w, hw, ht, rfl⟩)
  rw [div_le_div_iff₀ (by positivity) ht, one_mul]
  have lower := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 12+32*((L/2 : ℕ) : ℝ) by positivity)
  linarith

theorem strict_cost_lower {L : ℕ} {v : ℝ} (hl : 1 ≤ L) (hv : Value L v) :
    1 / (64*(L:ℝ)) < v := by
  by_cases h : L = 1
  · subst L
    obtain ⟨w, hw, _, ht, tm, heatw⟩ := Heat.construct 0
    have s := (heatw 0).2
    rw [state_zero, Heat.boundary] at s
    norm_num [Heat.flux, Heat.Q] at tm
    apply lt_of_lt_of_le _ (hv.1 ⟨w,hw,ht,rfl⟩)
    norm_num [tm,s]
  · have l : (1:ℝ) ≤ L := by exact_mod_cast hl
    have m : ((L/2 : ℕ):ℝ) ≤ L := by exact_mod_cast Nat.div_le_self _ _
    apply lt_of_lt_of_le _ (heat_lower (by omega : 2 ≤ L) hv)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)


end P004.Paper
