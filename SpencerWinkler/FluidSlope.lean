/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Statement

@[expose] public section

/-! A checker for the real one-run inequalities. Only integer slope lists
are computed. The soundness proof quantifies over arbitrary real times. -/

namespace P004.Paper.Fluid
noncomputable section

def gap (z : Scores) (i : ℕ) : ℝ := (z i - z (i+1))/2

def Ordered (z : Scores) : Prop :=
  ∀ i, 0 ≤ gap z i ∧ gap z (i+2) ≤ gap z i

theorem ordered_step {z : Scores} (o : Ordered z) (b : Bool) {s : ℝ} (hs : 0 ≤ s) :
    Ordered (step z b s) := by
  have pos : ∀ j, 0 ≤ flow z b s j := by
    intro j
    cases j with
    | zero => cases b <;> simp [flow, hs]
    | succ i => simp only [flow]; split; exact le_min hs (o i).1; exact le_rfl
  have down : ∀ j, flow z b s (j+2) ≤ flow z b s j := by
    intro j
    cases j with
    | zero => cases b <;> simp [flow]
    | succ i =>
      change flow z b s ((i+2)+1) ≤ flow z b s (i+1)
      have m : (i+2)%2 = i%2 := by omega
      simp only [flow, m]
      split; exact min_le_min le_rfl (o i).2; exact le_rfl
  intro i
  have rem : 0 ≤ gap z i - flow z b s (i+1) ∧
      gap z (i+2) - flow z b s ((i+2)+1) ≤ gap z i - flow z b s (i+1) := by
    have m : (i+2)%2 = i%2 := by omega
    simp only [flow, m, ← gap.eq_def]
    split
    · constructor
      · exact sub_nonneg.mpr (min_le_right _ _)
      · have le := (o i).2
        simp only [min_def]; split <;> split <;> linarith
    · simpa using o i
  have eq : ∀ j, gap (step z b s) j =
     gap z j - flow z b s (j+1) + (flow z b s j + flow z b s (j+2))/2 := by
    intro j; unfold gap step; ring
  rw [eq, eq]
  constructor
  · linarith only [rem.1, pos i, pos (i+2)]
  · linarith only [rem.2, down i, down (i+2)]

theorem ordered {w : Path} (hw : Legal w) : Ordered (scores w) := by
  induction w using List.reverseRecOn with
  | nil => simp [Ordered, scores, gap]
  | append_singleton w a ih =>
    have pref : Legal w := fun x hx => hw x (by simp [hx])
    simpa [scores] using ordered_step (ih pref) a.1 (hw a (by simp))

/- The excess from a run of duration s is its initial slope multiplied by s,
plus a list of successive slope differences multiplied by capped transfers. -/
def moveSum (z : Scores) (s : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, d::ds => d * min s (gap z i) + moveSum z s (i+2) ds

def weighted (z : Scores) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | i, d::ds => d * gap z i + weighted z (i+2) ds

def gain (z : Scores) (s : ℝ) (i : ℕ) (x : ℤ) (ds : List ℤ) :=
  x*s + moveSum z s i ds

variable {z : Scores} {s : ℝ} {i : ℕ} {x : ℤ} {ds : List ℤ}

theorem move_cap (o : Ordered z) (ds : List ℤ) (h : gap z i ≤ s) :
    moveSum z s i ds = weighted z i ds := by
  induction ds generalizing i with
  | nil => rfl
  | cons d ds ih =>
    rw [moveSum, weighted, min_eq_right h, ih ((o i).2.trans h)]

theorem gain_split (o : Ordered z) (d : ℤ) :
    gain z s i x (d::ds) =
    x*(s-min s (gap z i)) + gain z (min s (gap z i)) (i+2) (x+d) ds := by
  have he : moveSum z s (i+2) ds = moveSum z (min s (gap z i)) (i+2) ds := by
    rcases le_total s (gap z i) with le | le
    · rw [min_eq_left le]
    rw [min_eq_right le, move_cap o ds ((o i).2.trans le), move_cap o ds (o i).2]
  simp only [gain, moveSum, he, Int.cast_add]
  ring

def negTest (strict : Bool) (x : ℤ) : Bool :=
  if strict then decide (x < 0) else decide (x ≤ 0)

def down (strict : Bool) : ℤ → List ℤ → Bool
  | x, [] => negTest strict x
  | x, d::ds => negTest strict x && down strict (x+d) ds

theorem down_sound {strict : Bool} (o : Ordered z) (hs : 0 ≤ s)
    (test : down strict x ds) :
    gain z s i x ds ≤ 0 ∧ (strict → 0 < s → gain z s i x ds < 0) := by
  have slope : ∀ y, negTest strict y →
      (y:ℝ) ≤ 0 ∧ (strict → (y:ℝ) < 0) := by
    intro y hy
    cases strict
    · simp [negTest] at hy
      exact ⟨by exact_mod_cast hy, by simp⟩
    · simp [negTest] at hy
      exact ⟨by exact_mod_cast hy.le, fun _ => by exact_mod_cast hy⟩
  induction ds generalizing x i s with
  | nil =>
    have hx := slope x test
    simp only [gain, moveSum, add_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hx.1 hs,
      fun st h => mul_neg_of_neg_of_pos (hx.2 st) h⟩
  | cons d ds ih =>
    simp only [down, Bool.and_eq_true] at test
    have hx := slope x test.1
    have u := min_le_left s (gap z i)
    have v := ih (i:=i+2) (le_min hs (o i).1) test.2
    have a := mul_nonpos_of_nonpos_of_nonneg hx.1 (sub_nonneg.mpr u)
    rw [gain_split o]
    constructor
    · exact add_nonpos a v.1
    intro st hp
    rcases u.eq_or_lt with he | hl
    · exact add_neg_of_nonpos_of_neg a (v.2 st (by rw [he]; exact hp))
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_neg_of_pos (hx.2 st) (sub_pos.mpr hl)) v.1

/-- A strictly positive block, followed by strictly negative slopes. -/
def rising : ℤ → List ℤ → Bool
  | x, [] => decide (0 < x)
  | x, d::ds => decide (0 < x) && (rising (x+d) ds || down true (x+d) ds)

theorem rise_sound {t : ℝ} (o : Ordered z) (hs : 0 < s) (hst : s ≤ t)
    (ht : gap z i ≤ t) (test : rising x ds) (good : 0 ≤ gain z s i x ds) :
    gain z s i x ds ≤ x*t + weighted z i ds ∧
      (gain z s i x ds = x*t + weighted z i ds → s = t) := by
  induction ds generalizing x i s t with
  | nil =>
    simp [rising] at test
    have hx : (0:ℝ) < x := by exact_mod_cast test
    simp only [gain, moveSum, weighted, add_zero]
    exact ⟨mul_le_mul_of_nonneg_left hst hx.le, mul_left_cancel₀ hx.ne'⟩
  | cons d ds ih =>
    simp only [rising, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at test
    have hx : (0:ℝ) < x := by exact_mod_cast test.1
    by_cases h : gap z i ≤ s
    · rw [gain, move_cap o _ h]
      exact ⟨add_le_add_left (mul_le_mul_of_nonneg_left hst hx.le) _,
        fun he => mul_left_cancel₀ hx.ne' (add_right_cancel he)⟩
    have h' := lt_of_not_ge h
    rw [gain_split o, min_eq_left h'.le, sub_self, mul_zero, zero_add] at good ⊢
    rcases test.2 with up | dn
    · obtain ⟨h1,h2⟩ := ih hs h'.le (o i).2 up good
      rw [weighted]
      push_cast at h1 h2
      constructor
      · linarith only [h1, mul_le_mul_of_nonneg_left ht hx.le]
      intro he
      exfalso
      exact h'.ne (h2 (by linarith only [he,h1,mul_le_mul_of_nonneg_left ht hx.le]))
    exact False.elim ((down_sound o hs.le dn (i:=i+2)).2 rfl hs |>.not_ge <| good)


/-- First positive slope occurs after edge k, counting only the active pairs. -/
def peak : ℕ → ℤ → List ℤ → Bool
  | _, _, [] => false
  | 0, x, d::ds => decide (x < 0) && rising (x+d) ds
  | k+1, x, d::ds => decide (x < 0) && peak k (x+d) ds

def transfer : ℕ → ℤ → List ℤ → List ℤ
  | _, _, [] => []
  | 0, x, d::ds => (x+d)::ds
  | k+1, x, d::ds => 0 :: transfer k (x+d) ds

theorem peak_sound {k : ℕ} (o : Ordered z) (hs : 0 < s)
    (test : peak k x ds) (good : 0 ≤ gain z s i x ds) :
    gain z s i x ds ≤ weighted z i (transfer k x ds) ∧
      (gain z s i x ds = weighted z i (transfer k x ds) → s = gap z (i+2*k)) := by
  induction ds generalizing x i s k with
  | nil => simp [peak] at test
  | cons d ds ih =>
    have hx : (x:ℝ) < 0 := by
      have : x < 0 := by cases k <;> simp [peak] at test <;> exact test.1
      exact_mod_cast this
    let u := min s (gap z i)
    have hu : 0 < u := by
      by_contra! h
      have hu : min s (gap z i) = 0 :=
        le_antisymm h (le_min hs.le (o i).1)
      have mz : ∀ (j : ℕ) (as' : List ℤ), moveSum z 0 j as' = 0 := by
        intro j as'
        induction as' generalizing j with
        | nil => rfl
        | cons e es ih' => rw [moveSum, min_eq_left (o j).1, ih', mul_zero, add_zero]
      rw [gain_split o, hu, gain, mz, mul_zero, add_zero, add_zero, sub_zero] at good
      exact (mul_neg_of_neg_of_pos hx hs).not_ge good
    rw [gain_split o] at good ⊢
    have hnon := mul_nonpos_of_nonpos_of_nonneg hx.le
        (sub_nonneg.mpr (min_le_left s (gap z i)))
    have gu : 0 ≤ gain z u (i+2) (x+d) ds :=
      good.trans (add_le_of_nonpos_left hnon)
    have eqs : (x:ℝ)*(s-min s (gap z i)) = 0 → s = u :=
      fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx.ne)
    cases k with
    | zero =>
      simp [peak] at test
      obtain ⟨hh,he⟩ := rise_sound o hu (min_le_right _ _) (o i).2 test.2 gu
      rw [transfer, weighted, Nat.mul_zero, Nat.add_zero]
      refine ⟨(add_le_of_nonpos_left hnon).trans hh, ?_⟩
      intro h
      exact (eqs (by unfold u at hh; linarith only [hh,h,hnon])).trans
        (he (by unfold u; linarith only [h,hnon,hh]))
    | succ k =>
      simp [peak] at test
      obtain ⟨hh,he⟩ := ih hu test.2 gu
      rw [transfer, weighted, Int.cast_zero, zero_mul, zero_add,
        show i+2*(k+1) = i+2+2*k by omega]
      refine ⟨(add_le_of_nonpos_left hnon).trans hh, ?_⟩
      intro h
      exact (eqs (by unfold u at hh; linarith only [hh,h,hnon])).trans
        (he (by unfold u; linarith only [h,hnon,hh]))

end
end P004.Paper.Fluid
