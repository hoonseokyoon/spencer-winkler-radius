/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisRow

@[expose] public section

/-! Rational reconstruction from a list of pivot indices. The finite
maximization establishes existence independently of a fast search. -/
namespace P004.Paper.Synthesis
open Finset

def rgap (z : Vec) (i : ℕ) : ℚ := (z i - z (i+1))/2

def rflow (z : Vec) (b : Bool) (s : ℚ) : ℕ → ℚ
  | 0 => if b then s else 0
  | i+1 => if side i = b then min s (rgap z i) else 0

def rstep (z : Vec) (b : Bool) (s : ℚ) : Vec :=
  fun i => z i + rflow z b s i - rflow z b s (i+1)

def rstate : List ℕ → Vec
  | [] => rstep (fun _ => 0) true 1
  | i::xs => rstep (rstate xs) (side i) (rgap (rstate xs) i)

def replay : List ℕ → List (Bool × ℚ)
  | [] => [(true,1)]
  | i::xs => replay xs ++ [(side i, rgap (rstate xs) i)]

theorem replay_length (xs : List ℕ) : (replay xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [replay,ih]

theorem rstep_real {z : Vec} {y : Scores} (hz : ∀ i, (z i:ℝ) = y i)
    (b : Bool) (s : ℚ) (i : ℕ) : (rstep z b s i : ℝ) = step y b s i := by
  have h (j : ℕ) : (rflow z b s j : ℝ) = flow y b s j := by
    cases j with
    | zero => cases b <;> simp [rflow,flow]
    | succ j =>
      by_cases h : side j = b
      · have h' : decide (j%2=1) = b := h
        rw [rflow,flow,ite_eq_left h,ite_eq_left h',rgap,Rat.cast_min,
          Rat.cast_div,Rat.cast_sub,hz,hz]
        norm_num
      have h' : decide (j%2=1) ≠ b := h
      rw [rflow,flow,ite_eq_right h,ite_eq_right h',Rat.cast_zero]
  simp only [rstep,step,Rat.cast_sub,Rat.cast_add,h,hz]

theorem replay_scores (xs : List ℕ) (i : ℕ) :
    (rstate xs i:ℝ) = scores (realize (replay xs)) i := by
  induction xs generalizing i with
  | nil =>
    have h (j : ℕ) : (((fun _ : ℕ => (0:ℚ)) j):ℝ) = (fun _ => 0) j := by simp
    rw [rstate, rstep_real h]
    simp [replay,realize,scores]
  | cons j xs ih =>
    rw [rstate, rstep_real ih]
    simp [replay,realize,scores]

theorem replay_nil : replay [] = [(true,1)] := rfl

theorem replay_cons (i : ℕ) (xs : List ℕ) :
    realize (replay (i::xs)) =
      realize (replay xs) ++ [(side i, Fluid.gap (scores (realize (replay xs))) i)] := by
  have eq : (rgap (rstate xs) i : ℝ) = Fluid.gap (scores (realize (replay xs))) i := by
    rw [rgap,Fluid.gap,Rat.cast_div,Rat.cast_sub,replay_scores,replay_scores]
    norm_num
  rw [replay]
  simp only [realize,List.map_append,List.map_cons,List.map_nil]
  unfold realize at eq
  rw [eq]

theorem replay_legal (xs : List ℕ) : Legal (realize (replay xs)) := by
  induction xs with
  | nil => norm_num [replay,realize,Legal]
  | cons i xs ih =>
    rw [replay_cons]
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact ih x h
    rw [List.mem_singleton.mp h]
    exact (Fluid.ordered ih i).1

theorem replay_pos (xs : List ℕ) : 0 < time (realize (replay xs)) := by
  induction xs with
  | nil => norm_num [replay,realize,time]
  | cons i xs ih =>
    have hz := (Fluid.ordered (replay_legal xs) i).1
    rw [replay_cons]
    simpa [time] using add_pos_of_pos_of_nonneg ih hz

def ratio (L : ℕ) (xs : List ℕ) : ℚ :=
  rstate xs L / ((replay xs).map Prod.snd).sum

theorem ratio_real (L : ℕ) (xs : List ℕ) : (ratio L xs:ℝ) =
    scores (realize (replay xs)) L / time (realize (replay xs)) := by
  rw [ratio,Rat.cast_div,replay_scores,Rat.cast_list_sum]
  simp [time,realize,Function.comp_def]

theorem replay_hits (L : ℕ) (xs : List ℕ) :
    Hits L (ratio L xs) (realize (replay xs)) := by
  refine ⟨replay_legal _, replay_pos _, ?_⟩
  rw [ratio_real,div_mul_cancel₀ _ (replay_pos xs).ne']

def schedules (N : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | H+1 => insert [] (((range N) ×ˢ (schedules N H)).image (fun x => x.1 :: x.2))

theorem schedule_iff (N H : ℕ) (xs : List ℕ) :
    xs ∈ schedules N H ↔ xs.length < H+1 ∧ ∀ i ∈ xs, i < N := by
  induction H generalizing xs with
  | zero => cases xs <;> simp [schedules]
  | succ H ih =>
    cases xs with
    | nil => simp [schedules]
    | cons x xs =>
      simp only [schedules,mem_insert,mem_image,mem_product,mem_range, List.cons.injEq,
        List.length_cons,List.mem_cons,Nat.succ_lt_succ_iff]
      constructor
      · rintro (h|⟨⟨i,ys⟩,⟨hi,hy⟩,hh⟩)
        · contradiction
        change i = x ∧ ys = xs at hh
        rcases hh with ⟨rfl,rfl⟩
        obtain ⟨hl,hb⟩ := (ih _).mp hy
        exact ⟨hl,fun j hj => hj.elim (fun h => h.symm ▸ hi) (hb _)⟩
      rintro ⟨hl,hb⟩
      right
      exact ⟨(x,xs),⟨hb x (.inl rfl), (ih _).mpr ⟨hl,fun i hi => hb _ (.inr hi)⟩⟩,rfl,rfl⟩

theorem best_replay (L N H : ℕ) :
    ∃ xs : List ℕ, xs.length < H+1 ∧ (∀ i ∈ xs, i < N) ∧
    ∃ c : ℚ, Hits L c (realize (replay xs)) ∧
    ∀ ys : List ℕ, ys.length < H+1 → (∀ i ∈ ys, i < N) →
      scores (realize (replay ys)) L ≤ (c:ℝ) * time (realize (replay ys)) := by
  have nonempty : (schedules N H).Nonempty := ⟨[],(schedule_iff N H _).mpr (by simp)⟩
  obtain ⟨xs,hx,hmax⟩ := exists_max_image _ (ratio L) nonempty
  obtain ⟨hl,hb⟩ := (schedule_iff N H _).mp hx
  refine ⟨xs,hl,hb,ratio L xs,replay_hits _ _,?_⟩
  intro ys hlen hidx
  have h := hmax ys ((schedule_iff N H _).mpr ⟨hlen,hidx⟩)
  apply (div_le_iff₀ (replay_pos ys)).mp
  rw [← ratio_real]
  exact_mod_cast h

end P004.Paper.Synthesis
