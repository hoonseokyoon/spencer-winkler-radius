/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.ThreeEndpoint

@[expose] public section

namespace P004.Three

variable {α : Type*} {q : ℕ} {d f g : α → ℤ} {A : α} {C : Finset α}

theorem Can.nine {u : ℤ} (w : Can 3 q d) (pq : 1 ≤ q) (card : C.card = 9)
    (lb : ∀ i ∈ C, u ≤ d i) : 6*u + 64*(q : ℤ)+96 ≤ 14*(∑ i ∈ C, d i) := by
  obtain ⟨E, a, x, win, rfl⟩ := w
  have h := positive_nine pq win card lb
  omega

private theorem reverse_response (wf : Can 3 q f) (wg : Can 3 q g) (pq : 1 ≤ q)
    (card : C.card = 9) (pos : ∀ i ∈ C, 0 < d i) (p : Pair d f g)
    (ha : A ∈ C) (zero : f A = 0)
    (tight : 14*(∑ i ∈ C, f i) = 64*(q : ℤ)+96)
    (balance : (∑ i ∈ C, g i) = (∑ i ∈ C, f i) + 1) : False := by
  classical
  let B := C.erase A
  have cardB : B.card = 8 := by unfold B; rw [Finset.card_erase_of_mem ha, card]
  have out : A ∉ B := fun h => (Finset.mem_erase.mp h).1 rfl
  have ga : g A = 1 := by have := pos A ha; have := p A; omega
  have ef : (∑ i ∈ B, f i) = ∑ i ∈ C, f i := by
    unfold B
    rw [Finset.sum_erase_eq_sub ha, zero, sub_zero]
  have eg : (∑ i ∈ B, g i) = ∑ i ∈ C, f i := by
    unfold B
    rw [Finset.sum_erase_eq_sub ha, balance, ga]
    omega
  let v := (∑ i ∈ B, f i) - (4*(q : ℤ)+6)
  have ve : 7*v = 4*(q : ℤ)+6 := by unfold v; omega
  have high : 2 ≤ v := by omega
  have bound : ∀ i ∈ B, f i ≤ v := wf.omit_zero pq out cardB zero
  have all : ∀ i ∈ B, f i = v := by
    apply (Finset.sum_eq_sum_iff_of_le bound).mp
    rw [Finset.sum_const, nsmul_eq_mul, cardB]
    push_cast
    omega
  have alt : ∀ i ∈ B, g i = v-1 ∨ g i = v+1 := by
    intro i hi
    have := pos i (Finset.mem_erase.mp hi).2
    have := p i
    have := all i hi
    omega
  let V := B.filter (fun i => g i = v+1)
  have sub : V ⊆ B := Finset.filter_subset _ _
  have top : ∀ i ∈ V, g i = v+1 := fun _ hi => (Finset.mem_filter.mp hi).2
  have low : ∀ i ∈ B \ V, g i = v-1 := by
    intro i hi
    obtain ⟨mem, no⟩ := Finset.mem_sdiff.mp hi
    exact (alt i mem).resolve_right (fun h => no (Finset.mem_filter.mpr ⟨mem,h⟩))
  have sums := Finset.sum_sdiff (f := g) sub
  rw [sum_eq_const low, sum_eq_const top, Finset.card_sdiff_of_subset sub,
      Int.ofNat_sub (Finset.card_le_card sub), cardB, eg] at sums
  push_cast at sums
  have cv : V.card = 4 := by
    have : (V.card : ℤ) = 4 := by linarith only [sums, tight, ve]
    omega
  have cu : (B \ V).card = 4 := by rw [Finset.card_sdiff_of_subset sub, cardB, cv]
  have un := Finset.sdiff_union_of_subset sub
  apply locked wg pq ga (U := B \ V) (V := V) (by rw [un]; exact out)
    cu cv Finset.sdiff_disjoint _ top
  · rw [sum_eq_const low, cu]; push_cast; omega
  · rw [un]
    intro i hi
    have := alt i hi
    omega

private theorem majority (w : Can 3 (q+1) d) (card : C.card = 9) (pos : ∀ i ∈ C, 0 < d i) :
    ∃ f g, Can 3 q f ∧ Can 3 q g ∧ Pair d f g ∧
      (∑ i ∈ C, f i) + 5 ≤ ∑ i ∈ C, d i := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  obtain ⟨f,g,wf,wg,p,_⟩ := w.split j
  have b := p.pos_total pos
  by_cases side : (∑ i ∈ C, f i)+5 ≤ ∑ i ∈ C, d i
  · exact ⟨f,g,wf,wg,p,side⟩
  · exact ⟨g,f,wg,wf,p.swap,by omega⟩

/-- Strict before the first automatic survivor. This statement concerns
    any winning state and any nine labels with strictly positive demands. -/
theorem strict_nine {u : ℤ} (w : Can 3 q d) (pq : 1 ≤ q) (card : C.card = 9)
    (pos : ∀ i ∈ C, 0 < d i) (lb : ∀ i ∈ C, u ≤ d i) :
    6*u + 64*(q : ℤ)+96 < 14*(∑ i ∈ C, d i) := by
  induction q, pq using Nat.le_induction generalizing d u with
  | base =>
    have h := w.last C
    rw [card] at h
    have b := sum_ge_const lb
    rw [card] at b
    push_cast at b
    omega
  | succ q pq ih =>
    obtain ⟨f,g,wf,wg,p,loss⟩ := majority w card pos
    have lower : ∀ i ∈ C, u-1 ≤ f i := by
      intro i hi
      have := lb i hi
      have := p i
      omega
    by_cases stop : ∃ j ∈ C, f j = 0
    · obtain ⟨j, hj, zero⟩ := stop
      have first := lower j hj
      have z := wf.nine pq card (u := 0) (fun i _ => wf.nn i)
      have totals := p.pos_total pos
      apply lt_of_not_ge
      intro bad
      exact reverse_response wf wg pq card pos p hj zero (by omega) (by omega)
    · have still : ∀ i ∈ C, 0 < f i := by
        intro i hi
        have nz : f i ≠ 0 := fun h => stop ⟨i,hi,h⟩
        have := wf.nn i
        omega
      have next := ih wf still lower
      omega

end P004.Three

namespace P004
open Three

/-- The best possible uniform integer additive constant for all K≥9. -/
theorem list_three_optimal {α : Type*} {n : ℕ} {E : ℤ} {a : Strategy α} {K : Finset α}
    (card : 9 ≤ K.card) (win : Winner 3 n E a (fun _ => 0)) :
    15*E + 13 ≤ 7*(n : ℤ) := by
  have en := winner_budget (K := K) (by omega) win
  by_cases pos : 1 ≤ n
  · obtain ⟨C, _, hc⟩ := Finset.exists_subset_card_eq card
    let d := demand n E (fun _ : α => 0)
    have w : Can 3 n d := ⟨E, a, _, win, rfl⟩
    have eq : ∀ i ∈ C, d i = (n : ℤ)-E := by
      intro i _
      simpa [d, demand] using (max_eq_right (show 0 ≤ (n : ℤ)-E by omega))
    have b := strict_nine w pos hc (fun i hi => by rw [eq i hi]; omega)
      (fun i hi => (eq i hi).ge)
    rw [sum_eq_const eq, hc] at b
    push_cast at b
    omega
  · omega

theorem minimum_gap_nine :
    (∀ (n : ℕ) (E : ℤ) (a : Strategy (Fin 9)), Winner 3 n E a (fun _ => 0) →
      13 ≤ 7*(n : ℤ)-15*E) ∧
    ∃ (n : ℕ) (E : ℤ) (a : Strategy (Fin 9)),
      0 ≤ E ∧ Winner 3 n E a (fun _ => 0) ∧ 7*(n : ℤ)-15*E = 13 := by
  refine ⟨?_, thirteen_achievable⟩
  intro n E a win
  have := list_three_optimal (K := Finset.univ) (by decide) win
  omega

end P004
