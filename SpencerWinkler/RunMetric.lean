/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Quantile

@[expose] public section

/-! Lipschitz coupling, merging, and rounding, with a finite cut. -/
namespace P004.Paper.Transfer
noncomputable section

theorem edge_add {z : Scores} {k : ℕ} (b : Bool) (i : ℕ) (a d : ℝ) (hd : 0 ≤ d) :
    edge k z b a i + edge k (shift k z b a) b d i = edge k z b (a+d) i := by
  cases i with
  | zero => cases b <;> simp [edge]
  | succ i =>
    by_cases ha : decide (i%2 = 1) = b
    · have t := idle (z:=z) (k:=k) (s:=a) ha
      simp only [edge.eq_2, ite_eq_left ha]
      unfold shift
      rw [t.1,t.2]
      simp only [edge.eq_2, ite_eq_left ha]
      split
      · rfl
      · simp only [min_def]; split_ifs <;> linarith
    · simp [edge,ha]

theorem shift_add (z : Scores) (k : ℕ) (b : Bool) (a d : ℝ) (hd : 0 ≤ d) :
    shift k (shift k z b a) b d = shift k z b (a+d) := by
  funext i
  have p := edge_add (k:=k) (z:=z) b i a d hd
  have q := edge_add (k:=k) (z:=z) b (i+1) a d hd
  unfold shift at *
  linarith only [p,q]

theorem shift_nil {z : Scores} {k : ℕ} (hz : Sorted k z) (b : Bool) (i : ℕ)
    (h : Inside k i) : shift k z b 0 i = z i := by
  have p := pos_edge hz (s:=0) le_rfl b i (by unfold Inside at h; omega)
  have q := pos_edge hz (s:=0) le_rfl b (i+1) (by unfold Inside at h; omega)
  unfold shift
  linarith

/-- Replaying an integer number of copies on the infinite game. -/
theorem repeat_unit (w : List Bool) (b : Bool) (n : ℕ) :
    state 0 (unitPath (w ++ List.replicate n b)) =
      shift 0 (state 0 (unitPath w)) b n := by
  induction n with
  | zero =>
    rw [List.replicate_zero,List.append_nil,Nat.cast_zero]
    funext i
    exact (shift_nil (sorted (unit_legal w) 0) b i (Or.inl rfl)).symm
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, unit_next, ih, shift_add _ _ _ _ _ zero_le_one,
      Nat.cast_succ]

theorem left_value {k i : ℕ} {z : Scores} {s : ℝ} {b : Bool}
    (ha : decide (i%2 = 1) = b) :
    shift k z b s i = if i+1 = k then z i - s else
      max (z i - s) ((z i + z (i+1))/2) := by
  unfold shift
  rw [(idle ha).1,edge.eq_2,ite_eq_left ha]
  split
  · ring
  · simp only [max_def, min_def]; split_ifs <;> linarith

theorem right_value {k i : ℕ} {z : Scores} {s : ℝ} {b : Bool}
    (ha : decide (i%2 = 1) = b) (hk : i+1 ≠ k) :
    shift k z b s (i+1) = min (z (i+1) + s) ((z i + z (i+1))/2) := by
  unfold shift
  rw [(idle ha).2,edge.eq_2,ite_eq_left ha,ite_eq_right hk]
  simp only [min_def]; split_ifs <;> linarith

theorem first_value (k : ℕ) (z : Scores) (s : ℝ) :
    shift k z true s 0 = z 0 + s := by simp [shift,edge]

theorem other {i : ℕ} {b : Bool} (h : ¬decide ((i+1)%2 = 1) = b) :
    decide (i%2 = 1) = b := by
  cases b <;> simp at * <;> omega

theorem cut_le {w : Path} (k : ℕ) (i : ℕ) (h : i < k) :
    state k w i ≤ state 0 w i := by
  induction w using List.reverseRecOn generalizing i with
  | nil => exact le_rfl
  | append_singleton w a ih =>
    rw [app,app]
    have p := ih i h
    by_cases ha : decide (i%2 = 1) = a.1
    · rw [left_value ha,left_value ha,ite_eq_right (Nat.succ_ne_zero _)]
      split
      · exact le_max_of_le_left (by linarith)
      · exact max_le_max (by linarith) (by linarith [ih (i+1) (by omega)])
    · cases i with
      | zero =>
        have hb : a.1 = true := by simpa using ha
        rw [hb,first_value,first_value]; linarith
      | succ i =>
        rw [right_value (other ha) (by omega), right_value (other ha) (by omega)]
        exact min_le_min (by linarith) (by linarith [ih i (by omega)])

theorem cut_eq {w : Path} (k : ℕ) (i : ℕ) (h : i + w.length < k) :
    state k w i = state 0 w i := by
  induction w using List.reverseRecOn generalizing i with
  | nil => rfl
  | append_singleton w a ih =>
    rw [app,app]
    simp only [List.length_append,List.length_singleton] at h
    by_cases ha : decide (i%2 = 1) = a.1
    · rw [left_value ha,left_value ha,ite_eq_right (Nat.succ_ne_zero _),
        ite_eq_right (by omega),ih i (by omega), ih (i+1) (by omega)]
    · cases i with
      | zero =>
        have hb : a.1 = true := by simpa using ha
        rw [hb,first_value,first_value, ih 0 (by omega)]
      | succ i =>
        rw [right_value (other ha) (by omega), right_value (other ha) (by omega),
          ih i (by omega),ih (i+1) (by omega)]

theorem repeat_cut (k : ℕ) (w : List Bool) (b : Bool) (n i : ℕ) (hi : Inside k i) :
    state k (unitPath (w ++ List.replicate n b)) i =
      shift k (state k (unitPath w)) b n i := by
  have aux (m : ℕ) : state k (unitPath (w ++ List.replicate (m+1) b)) =
      shift k (state k (unitPath w)) b (↑(m+1 : ℕ)) := by
    induction m with
    | zero =>
      change state k (unitPath (w ++ [b])) = shift k (state k (unitPath w)) b (↑(1:ℕ))
      rw [Nat.cast_one,unit_next]
    | succ m ih =>
      rw [List.replicate_succ' (n:=m+1), ← List.append_assoc, unit_next, ih,
        shift_add _ _ _ _ _ zero_le_one, Nat.cast_succ (m+1)]
  cases n with
  | zero =>
    rw [List.replicate_zero,List.append_nil,Nat.cast_zero]
    exact (shift_nil (sorted (unit_legal w) k) b i hi).symm
  | succ n => rw [aux]

/-- Directional error suffices and can be controlled on a shrinking prefix. -/
theorem shift_error {k i : ℕ} (hi : Inside k (i+1)) {z y : Scores} {r s t : ℝ}
    (le : ∀ j ≤ i+1, z j ≤ y j + r) (d : s ≤ t+1) (d' : t ≤ s+1) (b : Bool) :
    shift 0 z b s i ≤ shift k y b t i + (r+1) := by
  have reg : i+1 ≠ k := by unfold Inside at hi; omega
  have p := le i (by omega)
  by_cases ha : decide (i%2 = 1) = b
  · rw [left_value ha,left_value ha,ite_eq_right (Nat.succ_ne_zero _),ite_eq_right reg]
    apply max_le
    · linarith only [p,d',le_max_left (y i - t) ((y i + y (i+1))/2)]
    · linarith only [p,le (i+1) le_rfl,le_max_right (y i - t) ((y i + y (i+1))/2)]
  · cases i with
    | zero =>
      have hb : b = true := by simpa using ha
      rw [hb, first_value,first_value]; linarith
    | succ i =>
      rw [right_value (other ha) (by omega), right_value (other ha)
        (by unfold Inside at hi; omega)]
      rw [← min_add_add_right]
      apply min_le_min <;> linarith [le i (by omega)]

theorem time_pos {w : Path} (h : Legal w) : 0 ≤ time w := by
  induction w using List.reverseRecOn with
  | nil => simp [time]
  | append_singleton w a ih =>
    rw [show time (w ++ [a]) = time w + a.2 by simp [time]]
    exact add_nonneg (ih (fun x hx => h x (by simp [hx]))) (h a (by simp))

theorem rounded (k : ℕ) {w : Path} (h : Legal w) :
    ∃ u : List Bool, u.length = ⌊time w⌋₊ ∧
      ∀ i, Inside k (i+w.length) →
        state 0 w i ≤ state k (unitPath u) i + w.length := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],by simp [time],fun i _ => by simp [state,unitPath]⟩
  | append_singleton w a ih =>
    have hw : Legal w := fun x hx => h x (by simp [hx])
    have hs := h a (by simp)
    have ht := time_pos hw
    have et : time (w ++ [a]) = time w + a.2 := by simp [time]
    obtain ⟨u,hu,le⟩ := ih hw
    let n := ⌊time w + a.2⌋₊ - ⌊time w⌋₊
    have l := Nat.floor_mono (show time w ≤ time w + a.2 by linarith)
    have en : (n:ℝ) = (⌊time w + a.2⌋₊:ℝ) - ⌊time w⌋₊ := Nat.cast_sub l
    have d : a.2 ≤ (n:ℝ)+1 ∧ (n:ℝ) ≤ a.2+1 := by
      constructor <;> linarith [Nat.floor_le ht,Nat.lt_floor_add_one (time w),
        Nat.floor_le (add_nonneg ht hs),Nat.lt_floor_add_one (time w + a.2)]
    refine ⟨u ++ List.replicate n a.1, ?_, ?_⟩
    · rw [List.length_append,List.length_replicate,hu,et, Nat.add_sub_of_le l]
    intro i hi
    simp only [List.length_append,List.length_singleton,Inside] at hi
    rw [app,repeat_cut k u a.1 _ _ (by unfold Inside; omega),List.length_append,
      List.length_singleton,Nat.cast_add,Nat.cast_one]
    apply shift_error (by unfold Inside; omega) _ d.1 d.2
    intro j hj
    exact le j (by unfold Inside;omega)

def stretch (c : ℝ) (w : Path) := w.map (fun a => (a.1,c*a.2))

theorem stretch_ok {c : ℝ} (hc : 0 ≤ c) {w : Path} (hw : Legal w) :
    Legal (stretch c w) := by
  intro a h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact mul_nonneg hc (hw b hb)

theorem stretch_time (c : ℝ) (w : Path) : time (stretch c w) = c * time w := by
  induction w with
  | nil => simp [time,stretch]
  | cons a w ih => simp [stretch,time] at *; rw [ih,mul_add]

theorem stretch_scores {c : ℝ} (hc : 0 ≤ c) (w : Path) :
    state 0 (stretch c w) = fun i => c * state 0 w i := by
  induction w using List.reverseRecOn with
  | nil => simp [state,stretch]
  | append_singleton w a ih =>
    rw [show stretch c (w ++ [a]) = stretch c w ++ [(a.1,c*a.2)] by simp [stretch],app,app,ih]
    have f (i : ℕ) :
        edge 0 (fun j => c * state 0 w j) a.1 (c*a.2) i =
        c * edge 0 (state 0 w) a.1 a.2 i := by
      cases i with
      | zero => cases a.1 <;> simp [edge]
      | succ i =>
        simp only [edge, Nat.succ_ne_zero, ↓reduceIte]
        split
        · rw [mul_min_of_nonneg _ _ hc]
          congr 1
          ring
        · rw [mul_zero]
    funext i
    unfold shift
    rw [f,f]
    ring

theorem grid (k n : ℕ) {w : Path} (hw : Legal w) (ht : 0 < time w)
    {i : ℕ} (hi : Inside k (i+w.length)) :
    ∃ u : List Bool, u.length = n ∧
      scores w i / time w * n ≤ state k (unitPath u) i + w.length := by
  let c := (n:ℝ) / time w
  have hc : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) ht.le
  obtain ⟨u,hu,le⟩ := rounded k (stretch_ok hc hw)
  rw [stretch_time, div_mul_cancel₀ _ ht.ne', Nat.floor_natCast] at hu
  have el : (stretch c w).length = w.length := List.length_map _
  have e := le i (el.symm ▸ hi)
  rw [stretch_scores hc, state_zero,el] at e
  refine ⟨u,hu,?_⟩
  convert e using 1
  unfold c
  ring

end
end P004.Paper.Transfer
