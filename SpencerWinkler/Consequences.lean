/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Statement
public import SpencerWinkler.ThreeOptimality
public import SpencerWinkler.OptimalThree

@[expose] public section

/-! Verified links between the frozen statements. These are not proofs of Main. -/
namespace P004.Paper
open Rule

theorem distance_iff {L n K d : ℕ} (h : Distance L n K d) (E : ℕ) :
    Can sw L n K E ↔ E < d := by
  constructor
  · rintro ⟨_, a, ha, hw⟩
    exact (h.2.2 a (ha rfl) E).mp hw
  · intro hd
    obtain ⟨a, ha⟩ := h.2.1
    exact ⟨Nat.zero_lt_of_lt h.1, a, fun _ => ha, (h.2.2 a ha E).mpr hd⟩

theorem distance_unique {L n K d e : ℕ} (h : Distance L n K d)
    (g : Distance L n K e) : d = e := by
  have iff' (k : ℕ) := (distance_iff h k).symm.trans (distance_iff g k)
  have := iff' d
  have := iff' e
  omega

theorem maximum_unique {m : Rule} {L n E x y : ℕ}
    (h : Maximum m L n E x) (g : Maximum m L n E y) : x = y :=
  le_antisymm (g.2 _ h.1) (h.2 _ g.1)

theorem value_unique {L : ℕ} {x y : ℝ} (h : Value L x) (g : Value L y) : x = y :=
  IsLUB.unique h g

theorem threshold_unique {m : Rule} {L : ℕ} {p q : ℝ}
    (h : Threshold m L p) (g : Threshold m L q) : p = q := by
  have same (r : ℝ) (hr : 0 ≤ r) :=
    (h.2.2 r hr).symm.trans (g.2.2 r hr)
  exact le_antisymm (le_of_not_gt (fun t => lt_irrefl q ((same q g.1.le).mp t)))
    (le_of_not_gt (fun t => lt_irrefl p ((same p h.1.le).mpr t)))

theorem target_row (L : ℕ) (z : Scores) :
    dot (List.replicate L 0 ++ [1]) z = z L := by
  unfold dot
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  rw [Finset.sum_range_succ]
  have small (i : ℕ) (hi : i ∈ Finset.range L) :
      ((List.replicate L (0 : ℚ) ++ [1]).getD i 0 : ℝ) * z i = 0 := by
    have hi' := Finset.mem_range.mp hi
    rw [List.getD, List.getElem?_append_left (by simpa using hi')]
    simp [hi']
  rw [Finset.sum_eq_zero small]
  rw [List.getD, List.getElem?_append_right (by simp)]
  simp

theorem cert_bound {L : ℕ} {c : Certificate} (hc : Certifies L c)
    {w : Path} (hw : Legal w) :
    ∀ p ∈ c.rows, dot p (scores w) ≤ c.speed * time w := by
  induction w using List.reverseRecOn with
  | nil =>
    intro p _
    simp [dot, scores, time]
  | append_singleton w a ih =>
    have pref : Legal w := fun x hx => hw x (by simp [hx])
    have hs := hw a (by simp)
    intro p hp
    obtain ⟨q,hq,h⟩ := hc.2.2.2.2 w pref a.1 a.2 hs p hp
    have sc : scores (w ++ [a]) = step (scores w) a.1 a.2 := by
      simp [scores]
    have tm : time (w ++ [a]) = time w + a.2 := by simp [time]
    rw [sc, tm, mul_add]
    exact h.trans (add_le_add (ih pref q hq) le_rfl)

/-- Local closure and a single witness certify the optimum against every legal
    finite sequence of real durations. No optimality assumption is used. -/
theorem cert_value {L : ℕ} {c : Certificate} (hc : Certifies L c) :
    Value L c.speed := by
  apply IsGreatest.isLUB
  constructor
  · obtain ⟨hw,ht,he⟩ := hc.2.1
    exact ⟨_,hw,ht,((div_eq_iff ht.ne').mpr he).symm⟩
  · rintro x ⟨w,hw,ht,rfl⟩
    apply (div_le_iff₀ ht).mpr
    have h := cert_bound hc hw _ hc.2.2.1
    rw [target_row] at h
    exact h

theorem cert_threshold (ha : A) {L : ℕ} (hl : 1 ≤ L) {c : Certificate}
    (hc : Certifies L c) : Threshold sw L ((1 - (c.speed:ℝ))/2) := by
  obtain ⟨v,hv,hr⟩ := (ha L hl).2
  rw [IsLUB.unique (cert_value hc) hv]
  exact hr.1

/-- Prior work is a named hypothesis only when interpreting the benchmark. -/
theorem compare_free (source : FreeLaw) (h : Comparison) {L : ℕ} (hl : 1 ≤ L)
    {p q : ℝ} (hs : Threshold sw L p) (hf : Threshold free L q) :
    (p = q ↔ L ≤ 2) ∧ (3 ≤ L → p < q) := by
  obtain ⟨x,hx,eq,lt,_⟩ := h.1 L hl
  rw [threshold_unique hs hx, threshold_unique hf (source L hl)]
  exact ⟨eq,lt⟩

theorem free_margin : Margin free 13 := by
  rintro n K E _ hk ⟨_,a,_,h⟩
  have hg := list_three_optimal (K := Finset.univ) (by simpa using hk) h
  exact_mod_cast hg

theorem free_attained : Can free 3 4 9 1 :=
  ⟨by decide, nineCode, (fun h => by cases h), nineCode_wins⟩

/-- A and B imply the rational SW error threshold without using FreeLaw. -/
theorem rational_threshold (ha : A) (hb : B) {L : ℕ} (hl : 1 ≤ L) :
    ∃ p : ℚ, Threshold sw L (p : ℝ) := by
  obtain ⟨_,_,_,_,_,_,all⟩ := hb
  obtain ⟨c,hc,_⟩ := all L hl
  exact ⟨(1-c.speed)/2, by simpa using cert_threshold ha hl hc⟩

/-- The numeric side condition in the external finite converse with a = 0
    and prefix length three. This lemma does not assume FreeLaw. -/
theorem benchmark_third {L : ℕ} (hl : 1 ≤ L) : (1:ℝ)/3 ≤ benchmark L := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  unfold benchmark
  rw [pow_succ, pow_add, pow_one]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

theorem prefix_three {L n : ℕ} (hl : 1 ≤ L) (hn : 3 ≤ n) :
    ⌈benchmark L * ((n-3 : ℕ) : ℝ)⌉ ≤ ⌊benchmark L * (n : ℝ)⌋ := by
  apply Int.ceil_le.mpr
  rw [Nat.cast_sub hn]
  norm_num
  linarith only [benchmark_third hl, Int.lt_floor_add_one (benchmark L * (n:ℝ))]

end P004.Paper
