/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisGain

@[expose] public section

/-! A non-improving letter is bounded by the current row. For an improving
letter the maximum is at zero duration or at the selected pivot gap. -/
namespace P004.Paper.Synthesis
open Finset
open Fluid (Ordered gap)
noncomputable section
variable {p : Vec} {N n r i j k : ℕ} {b : Bool} {c : ℚ}
variable {z : Scores} {s : ℝ}

theorem term_upper (o : Ordered z) (hs : 0 ≤ s) (p : Vec) (b : Bool) (i : ℕ) :
    term p b z s i ≤ (rise p b i:ℝ)*s := by
  by_cases h : side i = b
  · rw [term_on h]
    simp only [rise,h,↓reduceIte,Rat.cast_max,Rat.cast_zero]
    exact mul_le_mul (le_max_left _ _) (min_le_left _ _)
      (le_min hs (o i).1) (le_max_right _ _)
  simp [term_off h,rise,h]

theorem term_sum_upper (o : Ordered z) (hs : 0 ≤ s) (p : Vec) (b : Bool) (r : ℕ) :
    (root p b:ℝ) * s + ∑ i ∈ range r, term p b z s i ≤ (load p b r:ℝ)*s := by
  simp only [load,Rat.cast_add,Rat.cast_sum,add_mul,sum_mul]
  exact add_le_add_right (sum_le_sum fun i _ => term_upper o hs p b i) _

theorem load_safe (hp : GoodRow p N) (hle : load p b N ≤ c) (o : Ordered z)
    (hs : 0 ≤ s) : val N p (step z b s) ≤ val N p z + (c:ℝ)*s := by
  have le := term_sum_upper o hs p b N
  have x := val_step hp z b s
  have y := mul_le_mul_of_nonneg_right (show (load p b N:ℝ) ≤ c by exact_mod_cast hle) hs
  linarith only [le,x,y]

theorem Pivot.exact_head (a : Pivot p b c r) (hp : GoodRow p N) (o : Ordered z)
    (le : s ≤ gap z r) {k : ℕ} (hk : k ≤ r+1) :
    (root p b:ℝ) * s + ∑ i ∈ range k, term p b z s i = (load p b k:ℝ)*s := by
  simp only [load,Rat.cast_add,Rat.cast_sum,add_mul,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have li : i ≤ r := by have := mem_range.mp hi; omega
  by_cases h : side i = b
  · have g := gap_side o (h.trans a.info.1.symm) li
    rw [term_on h,min_eq_left (le.trans g),rise,ite_eq_left h,max_eq_left (a.before hp.hill li)]
  simp [term_off h,rise,h]

def tail (N k : ℕ) (p : Vec) (b : Bool) (z : Scores) (s : ℝ) :=
  ∑ i ∈ range N \ range k, term p b z s i

theorem val_split (hp : GoodRow p N) (z : Scores) (b : Bool) (s : ℝ) (hk : k ≤ N) :
    val N p (step z b s) - val N p z =
    ((root p b:ℝ)*s + ∑ i ∈ range k, term p b z s i) + tail N k p b z s := by
  rw [val_step hp]
  unfold tail
  rw [add_assoc, add_comm (∑ i ∈ range k, _),sum_sdiff (range_mono hk)]

theorem Pivot.late (a : Pivot p b c r) (hp : GoodRow p N) (o : Ordered z)
    (le : gap z r ≤ s) :
    val N p (step z b s) - (c:ℝ)*s ≤
    val N p (step z b (gap z r)) - (c:ℝ)*gap z r := by
  have hr := (a.lt hp hp.stop).le
  have h0 := term_sum_upper o ((o r).1.trans le) p b r
  have h1 := a.exact_head hp o (s:=gap z r) le_rfl (k:=r) (by omega)
  have u := val_split hp z b s (show r ≤ N by omega)
  have v := val_split hp z b (gap z r) (show r ≤ N by omega)
  have eq : tail N r p b z s = tail N r p b z (gap z r) := by
    apply sum_congr rfl
    intro i hi
    have il : r ≤ i := by simp at hi; omega
    by_cases h : side i = b
    · have gi := gap_side o (a.info.1.trans h.symm) il
      rw [term_on h, term_on h, min_eq_right (gi.trans le),min_eq_right gi]
    rw [term_off h,term_off h]
  have neg := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (show (load p b r:ℝ) ≤ c by exact_mod_cast a.prev)) (sub_nonneg.mpr le)
  linarith only [neg,h0,h1,u,v,eq]

theorem Pivot.last_rise (a : Pivot p b c r) (hp : GoodRow p N) :
    ∃ j < N, r ≤ j ∧ side j = b ∧ p j < p (j+1) ∧
      ∀ i < N, side i = b → p i < p (i+1) → i ≤ j := by
  let S := (range N).filter (fun i => side i = b ∧ p i < p (i+1))
  have hr : r ∈ S := mem_filter.mpr ⟨mem_range.mpr (by have := a.lt hp hp.stop; omega),
    a.info.1,a.info.2.1⟩
  have pos : S.Nonempty := ⟨r,hr⟩
  obtain ⟨hj,hb,hp⟩ := mem_filter.mp (max'_mem S pos)
  refine ⟨S.max' pos,mem_range.mp hj,le_max' _ _ hr,hb,hp,?_⟩
  intro i hi hbi hpi
  exact le_max' S i (mem_filter.mpr ⟨mem_range.mpr hi,hbi,hpi⟩)

theorem Pivot.common_scale (a : Pivot p b c r) (hp : GoodRow p N) (o : Ordered z)
    (hs : 0 ≤ s) (le : s ≤ gap z r) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ s ≤ u*gap z r ∧
      tail N (r+1) p b z s ≤ u * tail N (r+1) p b z (gap z r) := by
  obtain ⟨j,_,jr,jb,risej,last⟩ := a.last_rise hp
  have rg := gap_side o (a.info.1.trans jb.symm) jr
  have scale : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ s ≤ u * gap z r ∧
      (∀ d : ℝ, gap z j ≤ d → min s d ≤ u*d) ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ gap z j → u*d ≤ min s d := by
    rcases lt_or_ge s (gap z j) with low|high
    · have jpos := hs.trans_lt low
      let u := s / gap z j
      have h₁ : u ≤ 1 := (div_le_one jpos).mpr low.le
      have h₀ : 0 ≤ u := div_nonneg hs jpos.le
      have h₂ : s = u*gap z j := (div_mul_cancel₀ _ jpos.ne').symm
      refine ⟨u,h₀,h₁,h₂.le.trans (mul_le_mul_of_nonneg_left rg h₀),?_,?_⟩
      · intro d hd
        exact (min_le_left _ _).trans (h₂.le.trans (mul_le_mul_of_nonneg_left hd h₀))
      intro d dp hd
      exact le_min ((mul_le_mul_of_nonneg_left hd h₀).trans h₂.ge)
        (mul_le_of_le_one_left dp h₁)
    refine ⟨1,zero_le_one,le_rfl,by simpa using le,?_,?_⟩
    · intro d _; simp
    intro d _ hd
    rw [one_mul,min_eq_right (hd.trans high)]
  obtain ⟨u,hu,hu',us,up,dn⟩ := scale
  refine ⟨u,hu,hu',us,?_⟩
  unfold tail
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  simp at hi
  by_cases h : side i = b
  · have gi := gap_side o (a.info.1.trans h.symm) (show r ≤ i by omega)
    rw [term_on h, term_on h, min_eq_right gi,mul_left_comm u]
    rcases le_or_gt i j with ij|ij
    · have hch : 0 ≤ (changeAt p i:ℝ) := by
        exact_mod_cast (show 0 ≤ changeAt p i from sub_nonneg.mpr (hill_up hp.hill risej ij))
      exact mul_le_mul_of_nonneg_left (up _ (gap_side o (h.trans jb.symm) ij)) hch
    have hch : (changeAt p i:ℝ) ≤ 0 := by
      have hpi : p (i+1) ≤ p i := le_of_not_gt fun gt => ij.not_ge (last i hi.1 h gt)
      exact_mod_cast (show changeAt p i ≤ 0 from sub_nonpos.mpr hpi)
    exact mul_le_mul_of_nonpos_left (dn _ (o i).1 (gap_side o (jb.trans h.symm) ij.le)) hch
  rw [term_off h,term_off h,mul_zero]

theorem Pivot.early (a : Pivot p b c r) (hp : GoodRow p N) (o : Ordered z)
    (hs : 0 ≤ s) (le : s ≤ gap z r) :
    val N p (step z b s) - (c:ℝ)*s ≤
    max (val N p z) (val N p (step z b (gap z r)) - (c:ℝ)*gap z r) := by
  have decomp (t : ℝ) (lt : t ≤ gap z r) :
      val N p (step z b t) - (c:ℝ)*t - val N p z =
        ((load p b (r+1):ℝ) - c)*t + tail N (r+1) p b z t := by
    have eq := val_split hp z b t (a.lt hp hp.stop).le
    rw [a.exact_head hp o lt le_rfl] at eq
    linarith only [eq]
  obtain ⟨u,hu,hu',us,sc⟩ := a.common_scale hp o hs le
  have x := mul_le_mul_of_nonneg_left us
    (sub_nonneg.mpr (show (c:ℝ) ≤ load p b (r+1) by exact_mod_cast a.good.le))
  let A := val N p z
  let B := val N p (step z b (gap z r)) - (c:ℝ)*gap z r
  have y : val N p (step z b s) - (c:ℝ)*s - A ≤ u*(B-A) := by
    unfold A B
    rw [decomp s le,decomp (gap z r) le_rfl,mul_add,mul_left_comm u]
    exact add_le_add x sc
  change _ ≤ max A B
  rcases le_total A B with al|bl
  · rw [max_eq_right al]
    have z := mul_le_of_le_one_left (sub_nonneg.mpr al) hu'
    linarith only [y,z]
  rw [max_eq_left bl]
  exact sub_nonpos.mp (y.trans (mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr bl)))

theorem Pivot.bound (a : Pivot p b c r) (hp : GoodRow p N) (hf : Stops p n)
    (hn : n < N) (o : Ordered z) (hs : 0 ≤ s) :
    val N p (step z b s) ≤ val N p z + (c:ℝ)*s ∨
    val N p (step z b s) ≤ val N (newRow p b c r) z + (c:ℝ)*s := by
  simp only [← sub_le_iff_le_add]
  rw [← a.tight hp hf hn o]
  rcases le_total s (gap z r) with le|le
  · exact le_max_iff.mp (a.early hp o hs le)
  exact Or.inr (a.late hp o le)

end
end P004.Paper.Synthesis
