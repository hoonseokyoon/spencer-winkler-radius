/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.ThreeBarriers

@[expose] public section

namespace P004.Three

variable {α : Type*} {q : ℕ} {d f g : α → ℤ} {A : α} {U V C : Finset α}

theorem sum_le_const {z : ℤ} (h : ∀ i ∈ C, d i ≤ z) :
    (∑ i ∈ C, d i) ≤ (C.card : ℤ)*z := by
  simpa using C.sum_le_card_nsmul d z h

theorem sum_ge_const {z : ℤ} (h : ∀ i ∈ C, z ≤ d i) :
    (C.card : ℤ)*z ≤ ∑ i ∈ C, d i := by
  have b : (∑ _i ∈ C, z) ≤ ∑ i ∈ C, d i := Finset.sum_le_sum h
  simpa using b

theorem sum_eq_const {z : ℤ} (h : ∀ i ∈ C, d i = z) :
    (∑ i ∈ C, d i) = (C.card : ℤ)*z := by
  rw [Finset.sum_eq_card_nsmul h, nsmul_eq_mul]

theorem Can.omit_three (w : Can 3 q d) (pq : 1 ≤ q) (out : A ∉ C)
    (card : C.card = 8) (one : d A = 1) :
    ∀ i ∈ C, d i ≤ (∑ j ∈ C, d j) - (4*(q : ℤ)+5) := by
  classical
  intro i hi
  have size : (C.erase i).card = 7 := by rw [Finset.card_erase_of_mem hi, card]
  have b := w.barrier_three pq one (fun h => out (Finset.mem_erase.mp h).2) size
  rw [Finset.sum_erase_eq_sub hi] at b
  omega

theorem Can.omit_zero (w : Can 3 q d) (pq : 1 ≤ q) (out : A ∉ C)
    (card : C.card = 8) (zero : d A = 0) :
    ∀ i ∈ C, d i ≤ (∑ j ∈ C, d j) - (4*(q : ℤ)+6) := by
  classical
  intro i hi
  have size : (C.erase i).card = 7 := by rw [Finset.card_erase_of_mem hi, card]
  have b := w.after_zero pq zero (fun h => out (Finset.mem_erase.mp h).2) size
  rw [Finset.sum_erase_eq_sub hi] at b
  omega

theorem Can.remove_and_apply (w : Can 3 q d) (zero : d A = 0)
    {j : α} (one : d j = 1) (outA : A ∉ C) (outj : j ∉ C) (card : C.card = 3) :
    2*(q : ℤ)+1 ≤ ∑ i ∈ C, d i := by
  obtain ⟨e, we, eq⟩ := w.reserve zero
  have ej := (eq j (by rintro rfl; omega)).trans one
  exact (we.barrier_two ej outj card).trans (Finset.sum_le_sum
    fun i hi => (eq i (fun h => outA (h ▸ hi))).le)

private theorem no_new_zero {v vf vg : ℤ} (wf : Can 3 q f) (wg : Can 3 q g)
    (p : Pair d f g) (fa : f A = 0) (ga : g A = 1) (out : A ∉ U) (cu : U.card = 4)
    (pos : ∀ i ∈ U, 0 < d i) (uf : ∀ i ∈ U, f i ≤ vf) (ug : ∀ i ∈ U, g i ≤ vg)
    (tight : (∑ i ∈ U, d i)+3*v = 4*((q : ℤ)+1)+5)
    (tf : (∑ i ∈ U, f i)+3*vf = 4*(q : ℤ)+6)
    (tg : (∑ i ∈ U, g i)+3*vg = 4*(q : ℤ)+5)
    (values : vf+vg=2*v-1 ∧ vf ≤ v ∧ vg ≤ v) :
    ∀ i ∈ U, 0 < g i := by
  classical
  intro j hj
  apply lt_of_not_ge
  intro bad
  have gj : g j = 0 := le_antisymm bad (wg.nn j)
  have fj : f j = 1 := by have := p j; have := pos j hj; omega
  have triple : (U.erase j).card = 3 := by rw [Finset.card_erase_of_mem hj, cu]
  have outA : A ∉ U.erase j := fun h => out (Finset.mem_erase.mp h).2
  have outj : j ∉ U.erase j := fun h => (Finset.mem_erase.mp h).1 rfl
  have low := wg.remove_and_apply gj ga outj outA triple
  have high := wf.remove_and_apply fa fj outA outj triple
  have top := sum_le_const (C := U.erase j) (d := g) (z := vg)
    (fun i hi => ug i (Finset.mem_erase.mp hi).2)
  rw [Finset.sum_erase_eq_sub hj] at low high
  rw [Finset.sum_erase_eq_sub hj, triple] at top
  push_cast at top
  have cut : vf = v-1 := by omega
  have allf : ∀ i ∈ U, f i = d i :=
    (Finset.sum_eq_sum_iff_of_le (show ∀ i ∈ U, f i ≤ d i from
      fun i _ => by have := p i; omega)).mp (by omega)
  have strict : ∀ i ∈ U.erase j, g i ≤ vg-2 := by
    intro i hi
    have mem := (Finset.mem_erase.mp hi).2
    have := p i
    have := allf i mem
    have := uf i mem
    have := pos i mem
    omega
  have bound := sum_le_const strict
  rw [Finset.sum_erase_eq_sub hj, triple] at bound
  push_cast at bound
  omega

/-- A demand-one leader, four positive followers, and four equal demands.
    Excluding any high label saturates the seven-label inequality. -/
theorem locked {v : ℤ} [DecidableEq α] (w : Can 3 q d) (pq : 1 ≤ q) (one : d A = 1)
    (out : A ∉ U ∪ V) (cu : U.card = 4) (cv : V.card = 4) (sep : Disjoint U V)
    (pos : ∀ i ∈ U ∪ V, 0 < d i) (hi : ∀ i ∈ V, d i = v)
    (tight : (∑ i ∈ U, d i)+3*v = 4*(q : ℤ)+5) : False := by
  have card : (U ∪ V).card = 8 := by rw [Finset.card_union_of_disjoint sep, cu, cv]
  induction q, pq using Nat.le_induction generalizing d v with
  | base =>
    have upper := w.omit_three (by decide) out card one
    have low := sum_ge_const (C := U) (d := d) (z := 1)
      (fun i h => by have := pos i (Finset.mem_union_left V h); omega)
    have top := sum_le_const upper
    rw [cu] at low
    rw [card, Finset.sum_union sep, sum_eq_const hi, cv] at top
    push_cast at low top tight
    omega
  | succ q pq ih =>
    obtain ⟨f,g,wf,wg,p,leader⟩ := w.split A
    obtain ⟨fa,ga⟩ := leader one
    let vf := (∑ i ∈ U ∪ V, f i) - (4*(q : ℤ)+6)
    let vg := (∑ i ∈ U ∪ V, g i) - (4*(q : ℤ)+5)
    have uf : ∀ i ∈ U ∪ V, f i ≤ vf := wf.omit_zero pq out card fa
    have ug : ∀ i ∈ U ∪ V, g i ≤ vg := wg.omit_three pq out card ga
    have val : vf+vg=2*v-1 := by
      have a := p.pos_total pos
      rw [card, Finset.sum_union sep (f := d), sum_eq_const hi, cv] at a
      push_cast at a tight
      unfold vf vg
      omega
    have stay : ∀ i ∈ V, f i = vf ∧ g i = vg := by
      intro i hv
      have mem := Finset.mem_union_right U hv
      have := p i
      have := uf i mem
      have := ug i mem
      have := pos i mem
      have := hi i hv
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
    have values : vf+vg=2*v-1 ∧ vf ≤ v ∧ vg ≤ v := by
      have := p k
      have := stay k hk
      have := hi k hk
      omega
    have tf : (∑ i ∈ U, f i)+3*vf = 4*(q : ℤ)+6 := by
      have e : vf = (∑ i ∈ U ∪ V, f i) - (4*(q : ℤ)+6) := rfl
      rw [Finset.sum_union sep, sum_eq_const (show ∀ i ∈ V, f i = vf from
        fun i hi => (stay i hi).1), cv] at e
      push_cast at e
      omega
    have tg : (∑ i ∈ U, g i)+3*vg = 4*(q : ℤ)+5 := by
      have e : vg = (∑ i ∈ U ∪ V, g i) - (4*(q : ℤ)+5) := rfl
      rw [Finset.sum_union sep, sum_eq_const (show ∀ i ∈ V, g i = vg from
        fun i hi => (stay i hi).2), cv] at e
      push_cast at e
      omega
    have outU : A ∉ U := fun h => out (Finset.mem_union_left V h)
    rw [Nat.cast_succ] at tight
    have low := no_new_zero wf wg p fa ga outU cu
      (fun i h => pos i (Finset.mem_union_left V h))
      (fun i h => uf i (Finset.mem_union_left V h))
      (fun i h => ug i (Finset.mem_union_left V h)) tight tf tg values
    have high : 0 < vg := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
      exact (low j hj).trans_le (ug j (Finset.mem_union_left V hj))
    apply ih (v := vg) wg ga _ (fun i hv => (stay i hv).2) tg
    intro i hi
    rcases Finset.mem_union.mp hi with l | r
    · exact low i l
    · rw [(stay i r).2]
      exact high

end P004.Three
