/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisDyadic
public import SpencerWinkler.SynthesisAccess

@[expose] public section

/-! Polynomial size invariant of the forward simulation. The time, every
score, and every duration lie in the same dyadic grid and the number
of elapsed grid units is at most 3^k after k pivots. -/
namespace P004.Paper.Synthesis
open Poly

def elapsed (xs : List ℕ) := ((replay xs).map Prod.snd).sum
def tickWord (a : Bool × ℚ) := a.1 :: qword a.2
def replayWord (N : ℕ) (xs : List ℕ) :=
  packWord (many qword (row N (rstate xs)))
    (packWord (qword (elapsed xs)) (many tickWord (replay xs)))

theorem elapsed_real (xs : List ℕ) : (elapsed xs:ℝ) = time (realize (replay xs)) := by
  rw [elapsed,Rat.cast_list_sum]; simp [time,realize,Function.comp_def]

theorem duration_grid (xs : List ℕ) (a : Bool × ℚ) (ha : a ∈ replay xs) :
    Dyadic xs.length a.2 := by
  induction xs with
  | nil =>
    have eq : a = (true,1) := List.mem_singleton.mp ha
    rw [eq]
    exact ⟨1,by simp⟩
  | cons i xs ih =>
    rw [replay] at ha
    rcases List.mem_append.mp ha with h | h
    · exact (ih h).next
    rw [List.mem_singleton.mp h]
    have grid := (replay_grid xs).2
    simp only [rgap, Rat.cast_div, Rat.cast_sub, replay_scores, List.length_cons]
    norm_num
    exact ((grid i).sub (grid (i+1))).half

theorem replay_digit_size {xs : List ℕ} {x : ℚ} (h : Dyadic xs.length x)
    (lo : 0 ≤ (x:ℝ)) (hi : (x:ℝ) ≤ time (realize (replay xs))) :
    (qword x).length ≤ 6*xs.length + 5 := by
  let d := (2:ℕ)^xs.length
  let M := (3:ℕ)^xs.length
  have hd : 0 < d := pow_pos (by decide) _
  obtain ⟨m,hm⟩ := h.nat lo
  have eq : (d:ℚ)*x = (m:ℚ) := by
    apply Rat.cast_injective (α:=ℝ)
    simp only [d,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
    exact hm
  have el : x = Rat.divInt m d := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast,←eq,
      mul_div_cancel_left₀ _ (by positivity)]
  have dd : x.den ∣ d := by
    rw [el]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have de : x.den ≤ d := Nat.le_of_dvd hd dd
  have hn : 0 ≤ x := by exact_mod_cast lo
  have hh : (x.num:ℚ) ≤ m := by
    rw [← Rat.den_mul_eq_num, ←eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast de) hn
  have hh' : x.num ≤ (m:ℤ) := by exact_mod_cast hh
  have hp := Rat.num_nonneg.mpr hn
  have nu : x.num.natAbs ≤ m := by omega
  have mm : m ≤ M := by
    have h' := (mul_le_mul_of_nonneg_left hi
      (by positivity : (0:ℝ) ≤ 2^xs.length)).trans (replay_clock xs)
    rw [hm] at h'
    unfold M; exact_mod_cast h'
  have bm : M ≤ 2^(2*xs.length) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have msize := Nat.size_le_size (nu.trans (mm.trans bm))
  have dsize := Nat.size_le_size de
  rw [Nat.size_pow] at msize
  rw [show d = 2^xs.length by rfl,Nat.size_pow] at dsize
  rw [qword_length,Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  omega

theorem elapsed_size (xs : List ℕ) :
    (qword (elapsed xs)).length ≤ 6*xs.length+5 := by
  apply replay_digit_size (xs:=xs)
  · rw [elapsed_real]; exact (replay_grid xs).1
  · rw [elapsed_real]; exact (replay_pos xs).le
  rw [elapsed_real]

theorem state_size (xs : List ℕ) (i : ℕ) :
    (qword (rstate xs i)).length ≤ 6*xs.length+5 := by
  apply replay_digit_size (xs:=xs)
  · rw [replay_scores]; exact (replay_grid xs).2 i
  · rw [replay_scores]; exact (replay_score_bound xs i).1
  rw [replay_scores]; exact (replay_score_bound xs i).2

theorem tick_size (xs : List ℕ) (a : Bool × ℚ) (ha : a ∈ replay xs) :
    (tickWord a).length ≤ 6*xs.length+6 := by
  have hm : (a.1,(a.2:ℝ)) ∈ realize (replay xs) := List.mem_map_of_mem ha
  have hl := replay_legal xs
  have hnn : 0 ≤ (a.2:ℝ) := hl _ hm
  have le : (a.2:ℝ) ≤ time (realize (replay xs)) := by
    let w := realize (replay xs)
    have hu : ∀ (y : ℝ), y ∈ w.map Prod.snd → 0 ≤ y := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      exact hl t ht
    have hmem : (a.2:ℝ) ∈ w.map Prod.snd := List.mem_map_of_mem hm
    exact List.single_le_sum hu _ hmem
  exact Nat.succ_le_succ (replay_digit_size (duration_grid xs _ ha) hnn le)

theorem rstate_stop (xs : List ℕ) : Stops (rstate xs) (xs.length+1) := by
  induction xs with
  | nil =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ i => simp [rstate,rstep,rflow,rgap]
  | cons j xs ih =>
    intro i hi
    rw [List.length_cons] at hi
    have h (k : ℕ) (hk : xs.length+2 ≤ k) :
        rflow (rstate xs) (side j) (rgap (rstate xs) j) k = 0 := by
      cases k with
      | zero => omega
      | succ k =>
        rw [rflow,rgap.eq_def (rstate xs) k,ih k (by omega),ih (k+1) (by omega)]
        have hpos : 0 ≤ rgap (rstate xs) j := by
          have hgap := (Fluid.ordered (replay_legal xs) j).1
          have eq : (rgap (rstate xs) j:ℝ) = Fluid.gap (scores (realize (replay xs))) j := by
            rw [rgap,Fluid.gap, Rat.cast_div, Rat.cast_sub,replay_scores,replay_scores]
            norm_num
          rw [← eq] at hgap
          exact_mod_cast hgap
        simp [min_eq_right hpos]
    rw [rstate,rstep,ih i (by omega),h i hi,h (i+1) (by omega)]
    ring

end P004.Paper.Synthesis
