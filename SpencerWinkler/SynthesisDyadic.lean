/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisReplay

@[expose] public section

/-! Exact replay on progressively finer dyadic grids. The total number
of units grows by a factor at most three. Ratio separation therefore
needs only a linear number of binary cuts in the replay length. -/
namespace P004.Paper.Synthesis

def Dyadic (n : ℕ) (x : ℝ) := ∃ m : ℤ, (2:ℝ)^n * x = ↑m

namespace Dyadic
variable {n : ℕ} {x y : ℝ}

theorem zero (n : ℕ) : Dyadic n 0 := ⟨0,by simp⟩

theorem next (h : Dyadic n x) : Dyadic (n+1) x := by
  obtain ⟨m,h⟩ := h
  refine ⟨2*m, ?_⟩
  rw [pow_succ,Int.cast_mul,Int.cast_ofNat,← h]
  ring

theorem add (h : Dyadic n x) (g : Dyadic n y) : Dyadic n (x+y) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨m+k,by rw [mul_add,h,g,Int.cast_add]⟩

theorem sub (h : Dyadic n x) (g : Dyadic n y) : Dyadic n (x-y) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨k,g⟩ := g
  exact ⟨m-k,by rw [mul_sub,h,g,Int.cast_sub]⟩

theorem half (h : Dyadic n x) : Dyadic (n+1) (x/2) := by
  obtain ⟨m,h⟩ := h
  exact ⟨m,by rw [pow_succ,← h]; ring⟩

theorem cap (h : Dyadic n x) (g : Dyadic n y) : Dyadic n (min x y) := by
  rcases le_total x y with hi|hi
  · rwa [min_eq_left hi]
  rwa [min_eq_right hi]

theorem nat (h : Dyadic n x) (hx : 0 ≤ x) : ∃ m : ℕ, (2:ℝ)^n * x = ↑m := by
  obtain ⟨m,h⟩ := h
  have hm : (0:ℝ) ≤ m := h ▸ mul_nonneg (by positivity) hx
  have hi : 0 ≤ m := by exact_mod_cast hm
  exact ⟨m.toNat,by rw [h,← Int.cast_natCast,Int.toNat_of_nonneg hi]⟩

end Dyadic

theorem step_grid {z : Scores} {s : ℝ} {n : ℕ} (hz : ∀ i, Dyadic n (z i))
    (hs : Dyadic (n+1) s) (b : Bool) (i : ℕ) :
    Dyadic (n+1) (step z b s i) := by
  have hf (j : ℕ) : Dyadic (n+1) (flow z b s j) := by
    cases j with
    | zero => rw [flow]; split; exact hs; exact .zero _
    | succ j =>
      rw [flow]; split
      · exact hs.cap (((hz j).sub (hz (j+1))).half)
      exact .zero _
  exact ((hz i).next.add (hf i)).sub (hf (i+1))

theorem replay_grid (xs : List ℕ) :
    Dyadic xs.length (time (realize (replay xs))) ∧
    ∀ i, Dyadic xs.length (scores (realize (replay xs)) i) := by
  induction xs with
  | nil =>
    have h1 : Dyadic 0 1 := ⟨1,by norm_num⟩
    constructor
    · simpa [realize,replay,time] using h1
    intro i
    have h (j : ℕ) : Dyadic 0 (flow (fun _ => 0) true 1 j) := by
      cases j with
      | zero => exact h1
      | succ j => norm_num [flow]; exact .zero _
    have e := ((Dyadic.zero 0).add (h i)).sub (h (i+1))
    simpa only [replay,realize,scores,List.length_nil,List.map_cons,List.map_nil,
      List.foldl_cons,List.foldl_nil,Rat.cast_one,step] using e
  | cons i xs ih =>
    rw [replay_cons,List.length_cons]
    let z := scores (realize (replay xs))
    have hg : Dyadic (xs.length+1) (Fluid.gap z i) :=
      ((ih.2 i).sub (ih.2 (i+1))).half
    constructor
    · simpa [time,z] using ih.1.next.add hg
    intro j
    simpa [scores,z] using step_grid ih.2 hg (side i) j

theorem replay_score_bound (xs : List ℕ) (i : ℕ) :
    0 ≤ scores (realize (replay xs)) i ∧
    scores (realize (replay xs)) i ≤ time (realize (replay xs)) := by
  have hp := Transfer.state_nonneg (replay_legal xs) i
  have ht := Transfer.ordered_scores (replay_legal xs) (Nat.zero_le i)
  rw [Transfer.state_zero] at hp ht
  refine ⟨hp,ht.trans ?_⟩
  simpa using Transfer.optimal_cap (replay_legal xs) 0

theorem replay_clock (xs : List ℕ) :
    (2:ℝ)^xs.length * time (realize (replay xs)) ≤ 3^xs.length := by
  induction xs with
  | nil => norm_num [replay,realize,time]
  | cons i xs ih =>
    have hgap : Fluid.gap (scores (realize (replay xs))) i ≤ time (realize (replay xs))/2 := by
      rw [Fluid.gap]
      linarith only [(replay_score_bound xs i).2,(replay_score_bound xs (i+1)).1]
    rw [List.length_cons, pow_succ, pow_succ, replay_cons]
    have he : ∀ (w : Path) (x : Bool × ℝ), time (w ++ [x]) = time w + x.2 :=
      fun w x => by simp [time]
    rw [he]
    linarith only [ih,mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (2:ℝ)^xs.length)]

theorem ratio_nonneg (L : ℕ) (xs : List ℕ) : 0 ≤ ratio L xs := by
  have h : (0:ℝ) ≤ ratio L xs := by
    rw [ratio_real]; exact div_nonneg (replay_score_bound xs L).1 (replay_pos xs).le
  exact_mod_cast h

theorem ratio_le (L : ℕ) (xs : List ℕ) : ratio L xs ≤ 1 := by
  have h : (ratio L xs:ℝ) ≤ 1 := by
    rw [ratio_real,div_le_iff₀ (replay_pos xs),one_mul]
    exact (replay_score_bound xs L).2
  exact_mod_cast h


theorem ratio_den {L H : ℕ} {xs : List ℕ} (hx : xs.length ≤ H) :
    ∃ m k : ℕ, m ≤ k ∧ 0 < k ∧ k ≤ 3^H ∧ ratio L xs = (m:ℚ) / k := by
  have h := replay_grid xs
  obtain ⟨k,hk⟩ := h.1.nat (replay_pos xs).le
  obtain ⟨m,hm⟩ := (h.2 L).nat (replay_score_bound xs L).1
  have hs : (0:ℝ) < 2^xs.length := by positivity
  have hk0 : (0:ℝ) < k := hk ▸ mul_pos hs (replay_pos xs)
  have hmk : (m:ℝ) ≤ k := by
    rw [← hm,← hk]
    exact mul_le_mul_of_nonneg_left (replay_score_bound xs L).2 hs.le
  have hk3 : (k:ℝ) ≤ 3^H := by
    rw [← hk]
    exact (replay_clock xs).trans (pow_le_pow_right₀ (by norm_num) hx)
  refine ⟨m,k,by exact_mod_cast hmk,by exact_mod_cast hk0,by exact_mod_cast hk3,?_⟩
  have he : (ratio L xs:ℝ) = (m:ℝ)/k := by
    rw [ratio_real,← hm,← hk,mul_div_mul_left _ _ hs.ne']
  apply Rat.cast_injective (α:=ℝ)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]; exact he

theorem ratio_sep {L H : ℕ} {xs ys : List ℕ}
    (hx : xs.length ≤ H) (hy : ys.length ≤ H) (hl : ratio L xs < ratio L ys) :
    ratio L xs + 1 / (3:ℚ)^(2*H) ≤ ratio L ys := by
  obtain ⟨m,k,_,hk,uk,hx'⟩ := ratio_den (L:=L) hx
  obtain ⟨a,b,_,hb,ub,hy'⟩ := ratio_den (L:=L) hy
  have kb : (0:ℚ) < k := by exact_mod_cast hk
  have bb : (0:ℚ) < b := by exact_mod_cast hb
  rw [hx',hy',div_lt_div_iff₀ kb bb] at hl
  have he : m*b + 1 ≤ a*k := Nat.succ_le_of_lt (by exact_mod_cast hl)
  have he' : (m:ℚ)*b + 1 ≤ a*k := by exact_mod_cast he
  have hi : (1:ℚ) ≤ a*k - b*m := by linarith
  have hu : (b:ℚ)*k ≤ (3:ℚ)^(2*H) := by
    rw [two_mul,pow_add]
    exact_mod_cast Nat.mul_le_mul ub uk
  rw [hx',hy',add_comm, ← le_sub_iff_add_le,div_sub_div _ _ bb.ne' kb.ne',
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hu.trans (le_mul_of_one_le_left (by positivity) hi)

theorem width_lt (H : ℕ) : 1 / (2:ℚ)^(4*H+1) < 1 / (3:ℚ)^(2*H) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [pow_succ,pow_mul,pow_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℚ)^2 ≤ 2^4) H)
    (lt_mul_of_one_lt_right (by positivity) (by norm_num))

end P004.Paper.Synthesis
