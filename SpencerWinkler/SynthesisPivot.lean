/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisRow

@[expose] public section

/-! Structure preserved by a single backward step. -/
namespace P004.Paper.Synthesis
open Finset
variable {p : Vec} {N n r i j k : ℕ} {b : Bool} {c : ℚ}

theorem Pivot.bracket (a : Pivot p b c r) (i : ℕ) :
    let q := newRow p b c r
    (∃ j, i ≤ j+1 ∧ j ≤ i+1 ∧ p j ≤ q i) ∧
    (∃ j, i ≤ j+1 ∧ j ≤ i+1 ∧ (j=i+1 → side i=b) ∧ (i=j+1 → side j=b) ∧ q i ≤ p j) := by
  by_cases h : side i = b
  · rcases a.pair h with x|x
    · exact ⟨⟨i,by omega,by omega,x.1⟩,
        ⟨i+1,by omega,by omega,fun _ => h,by omega,x.2.1.trans x.2.2⟩⟩
    exact ⟨⟨i+1,by omega,by omega,x.1.trans x.2.1⟩,
      ⟨i,by omega,by omega,by omega,by omega,x.2.2⟩⟩
  cases i with
  | zero =>
    have eq : newRow p b c r 0 = p 0 := by simp [newRow, send_ne h,back]
    exact ⟨⟨0,by omega,by omega,eq.ge⟩,⟨0,by omega,by omega,by omega,by omega,eq.le⟩⟩
  | succ i =>
    rw [side_succ] at h
    have h' : side i = b := by cases h₁ : side i <;> cases b <;> simp_all
    rcases a.pair h' with x|x
    · exact ⟨⟨i,by omega,by omega,x.1.trans x.2.1⟩,
        ⟨i+1,by omega,by omega,by omega,by omega,x.2.2⟩⟩
    exact ⟨⟨i+1,by omega,by omega,x.1⟩,
      ⟨i,by omega,by omega,by omega,fun _ => h',x.2.1.trans x.2.2⟩⟩

theorem Pivot.hill (a : Pivot p b c r) (hp : Hill p) : Hill (newRow p b c r) := by
  intro i j k ij jk
  let q := newRow p b c r
  by_contra! bad
  obtain ⟨x,y⟩ := lt_min_iff.mp bad
  have lt : i < j := lt_of_le_of_ne ij (by rintro rfl; exact lt_irrefl _ x)
  have gt : j < k := lt_of_le_of_ne jk (by rintro rfl; exact lt_irrefl _ y)
  obtain ⟨u,hu,hu',ut⟩ := (a.bracket j).1
  obtain ⟨v,hv,hv',rv,_,vt⟩ := (a.bracket i).2
  obtain ⟨w,hw,hw',_,lw,wt⟩ := (a.bracket k).2
  have left : ∃ v ≤ u, q j < p v := by
    by_cases le : v ≤ u
    · exact ⟨v,le,x.trans_le vt⟩
    have eq : j = i+1 := by omega
    subst j
    rcases a.pair (rv (by omega)) with l|l
    · exact False.elim (x.not_ge l.2.1)
    exact ⟨i,by omega,x.trans_le l.2.2⟩
  have right : ∃ w ≥ u, q j < p w := by
    by_cases le : u ≤ w
    · exact ⟨w,le,y.trans_le wt⟩
    have eq : k = j+1 := by omega
    have ws : side j = b := (show j = w by omega) ▸ lw (by omega)
    subst k
    rcases a.pair ws with l|l
    · exact ⟨j+1,by omega,y.trans_le l.2.2⟩
    exact False.elim (y.not_ge l.2.1)
  obtain ⟨v',vl,vh⟩ := left
  obtain ⟨w',wl,wh⟩ := right
  exact (lt_min vh wh).not_ge ((hp v' u w' vl wl).trans ut)

theorem Pivot.stops (a : Pivot p b c r) (hp : Stops p n) :
    Stops (newRow p b c r) (n+1) := by
  intro i hi
  obtain ⟨⟨u,hu,_,ul⟩,⟨v,hv,_,_,_,vl⟩⟩ := a.bracket i
  rw [hp u (by omega)] at ul
  rw [hp v (by omega)] at vl
  exact le_antisymm vl ul

theorem Pivot.pos (a : Pivot p b c r) (hp : GoodRow p N) (i : ℕ) :
    0 ≤ newRow p b c r i := by
  obtain ⟨u,_,_,ul⟩ := (a.bracket i).1
  exact (hp.pos u).trans ul

theorem Pivot.lt (a : Pivot p b c r) (hp : GoodRow p N) (hs : Stops p n) :
    r+1 < n := by
  by_contra! g
  have := (hp.pos r).trans_lt a.info.2.1
  rw [hs _ g] at this
  exact lt_irrefl _ this

theorem Pivot.send_stop (a : Pivot p b c r) (hp : GoodRow p N)
    (hs : Stops p n) (hi : n ≤ i) : send p b c r i = 0 := by
  have := a.lt hp hs
  simp [send, show ¬i<r by omega, show i≠r by omega, changeAt, hs _ hi, hs (i+1) (by omega)]

theorem sum_sub_back (u : Vec) (n : ℕ) :
    ∑ i ∈ range (n+1), (u i - back u i) = u n := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    rw [sum_range_succ, ih, back]
    ring

theorem Pivot.goodRow (a : Pivot p b c r) (hp : GoodRow p N)
    (hs : Stops p n) (hn : n < N) : GoodRow (newRow p b c r) N := by
  refine ⟨a.pos hp, ?_, a.hill hp.hill, fun i hi => a.stops hs i (by omega)⟩
  cases N with
  | zero => omega
  | succ N =>
    have h : ∀ i, newRow p b c r i = p i + (send p b c r i - back (send p b c r) i) :=
      fun i => by unfold newRow; ring
    simp only [Mass, h, sum_add_distrib, sum_sub_back,
      a.send_stop hp hs (show n ≤ N by omega), add_zero]
    exact hp.mass

theorem Pivot.before (a : Pivot p b c r) (hp : Hill p) (le : i ≤ r) :
    0 ≤ changeAt p i := sub_nonneg.mpr (hill_up hp a.info.2.1 le)

theorem Pivot.flat (a : Pivot p b c r) (hp : Hill p) : Flat (newRow p b c r) b := by
  intro i hi
  obtain ⟨h,k⟩ := new_pair (p:=p) (r:=r) (c:=c) hi
  rw [h,k]
  rcases le_or_gt i r with le|lt
  · have up := a.before hp le
    have u := a.between i
    unfold changeAt at u up
    rcases u with u|u <;> linarith
  simp only [send,hi,show ¬i<r by omega,show i ≠ r by omega,↓reduceIte,changeAt]
  linarith

theorem Pivot.same_root (b : Bool) (p : Vec) (c : ℚ) (r : ℕ) :
    root (newRow p b c r) b = root p b := by
  cases b
  · rfl
  simp [root, newRow, back, send, side]

theorem Pivot.closed (a : Pivot p b c r) (hp : Hill p) (k : ℕ) :
    load (newRow p b c r) b k ≤ c := by
  have h (i : ℕ) (le : i ≤ r) : rise (newRow p b c r) b i = rise p b i - 2*send p b c r i := by
    by_cases hi : side i = b
    · obtain ⟨l,v⟩ := new_pair (p:=p) (r:=r) (c:=c) hi
      have nn := sub_nonneg.mpr (a.flat hp i hi)
      simp only [rise,hi,↓reduceIte,changeAt]
      rw [max_eq_left nn, max_eq_left (show 0 ≤ p (i+1)-p i from a.before hp le),l,v]
      ring
    simp [rise,hi,send_ne hi]
  have hpre (t : ℕ) (le : t ≤ r) :
      load (newRow p b c r) b t = load p b t := by
    unfold load
    rw [Pivot.same_root]
    congr 1
    apply sum_congr rfl
    intro i hi
    have il := mem_range.mp hi
    rw [h _ (by omega)]
    simp [send,show i < r by omega]
  induction k with
  | zero => rw [hpre _ (by omega)]; exact (load_mono _ _ (Nat.zero_le _)).trans a.prev
  | succ k ih =>
    rcases lt_trichotomy k r with kl|ke|kg
    · rw [hpre _ kl]
      exact (load_mono _ _ kl).trans a.prev
    · subst k
      rw [load_succ, hpre _ le_rfl, h _ le_rfl]
      simp only [send,a.info.1,lt_self_iff_false,↓reduceIte,load_succ]
      linarith
    rw [load_succ]
    suffices rise (newRow p b c r) b k = 0 by rwa [this,add_zero]
    by_cases hk : side k = b
    · obtain ⟨l,v⟩ := new_pair (p:=p) (r:=r) (c:=c) hk
      simp only [rise,hk,↓reduceIte,changeAt,v,l,send,show ¬k<r by omega,
        show k≠r by omega]
      rw [show p (k+1) - (p (k+1) - p k) / 2 -
        (p k + (p (k+1) - p k) / 2) = 0 by ring, max_self]
    simp [rise,hk]

end P004.Paper.Synthesis
