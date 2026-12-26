/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.OptimalThree

@[expose] public section

/-! Work in demands, keeping an actual binary feedback strategy as a witness. -/
namespace P004.Three

variable {α : Type*} {q L : ℕ} {d f g : α → ℤ} {A : α} {C : Finset α}

def Can (L q : ℕ) (d : α → ℤ) : Prop :=
  ∃ (E : ℤ) (a : Strategy α) (x : α → ℤ), Winner L q E a x ∧ d = demand q E x

theorem Can.nn (w : Can L q d) (i : α) : 0 ≤ d i := by
  obtain ⟨_, _, _, _, rfl⟩ := w
  unfold demand
  omega

theorem Can.reserve (w : Can (L+1) q d) (zero : d A = 0) :
    ∃ e, Can L q e ∧ ∀ i, i ≠ A → e i = d i := by
  obtain ⟨E, a, x, win, rfl⟩ := w
  have safe : x A ≤ E-q := by unfold demand at zero; omega
  obtain ⟨y, ok, eq⟩ := P004.reserve win safe
  refine ⟨demand q E y, ⟨E, a, y, ok, rfl⟩, ?_⟩
  intro i ne
  unfold demand
  rw [eq i ne]

def Pair (d f g : α → ℤ) : Prop :=
  ∀ i, 0 ≤ f i ∧ 0 ≤ g i ∧ f i ≤ d i ∧ g i ≤ d i ∧
    d i ≤ f i+1 ∧ d i ≤ g i+1 ∧ (0 < d i → f i + g i = 2*d i-1)

theorem Pair.swap (p : Pair d f g) : Pair d g f :=
  fun i => by have := p i; omega

theorem Can.split (w : Can L (q+1) d) (j : α) :
    ∃ f g, Can L q f ∧ Can L q g ∧ Pair d f g ∧ (d j = 1 → f j = 0 ∧ g j = 1) := by
  obtain ⟨E, a, x, win, rfl⟩ := w
  let b := a [] j
  refine ⟨demand q E (move a x b), demand q E (move a x (!b)),
    ⟨E, after a b, _, winner_after win b, rfl⟩,
    ⟨E, after a (!b), _, winner_after win (!b), rfl⟩, ?_, ?_⟩
  · intro i
    unfold demand move
    cases b <;> cases h : a [] i <;> simp <;> omega
  · unfold b demand move
    cases h : a [] j <;> simp <;> omega

theorem Pair.total (p : Pair d f g) (C : Finset α) :
    (∑ i ∈ C, f i) + (∑ i ∈ C, g i) + C.card =
    2*(∑ i ∈ C, d i) + ((C.filter (fun i => d i = 0)).card : ℤ) := by
  rw [show (C.card : ℤ) = ∑ _i ∈ C, (1 : ℤ) by simp, Finset.natCast_card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have := p i
  split <;> omega

theorem Pair.pos_total (p : Pair d f g) (pos : ∀ i ∈ C, 0 < d i) :
    (∑ i ∈ C, f i) + (∑ i ∈ C, g i) + C.card = 2*(∑ i ∈ C, d i) := by
  have z : C.filter (fun i => d i = 0) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hi
    have := pos i mem
    omega
  simpa [z] using p.total C

theorem Can.triple (w : Can 1 q d) (card : C.card = 3) :
    2*(q : ℤ)+2 ≤ ∑ i ∈ C, d i := by
  obtain ⟨_, _, _, win, rfl⟩ := w
  have h := full_demand win (C := C) (by exact card)
  rw [show mass 1 = 1 by decide] at h
  push_cast at h
  omega

theorem Can.seven (w : Can 2 q d) (pq : 1 ≤ q) (card : C.card = 7) :
    4*(q : ℤ)+6 ≤ ∑ i ∈ C, d i := by
  obtain ⟨_, _, _, win, rfl⟩ := w
  have h := positive_full pq win (C := C) (by exact card)
  rw [show mass 2 = 3 by decide] at h
  push_cast at h
  omega

theorem Can.after_zero (w : Can 3 q d) (pq : 1 ≤ q)
    (zero : d A = 0) (out : A ∉ C) (card : C.card = 7) :
    4*(q : ℤ)+6 ≤ ∑ i ∈ C, d i := by
  obtain ⟨e, ok, eq⟩ := w.reserve zero
  apply le_trans (ok.seven pq card)
  exact Finset.sum_le_sum fun i hi => (eq i (fun h => out (h ▸ hi))).le

theorem Can.last (w : Can L 1 d) (C : Finset α) :
    2*((C.card : ℤ)-L) ≤ ∑ i ∈ C, d i := by
  obtain ⟨_, _, _, win, rfl⟩ := w
  exact last_round win C

theorem Can.zeros (w : Can L q d) (C : Finset α) :
    (C.filter (fun i => d i = 0)).card ≤ L := by
  obtain ⟨E, a, x, win, rfl⟩ := w
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨W, sub, card⟩ := Finset.exists_subset_card_eq (show L+1 ≤ _ from bad)
  refine win ⟨List.replicate q false, by simp, W, card, ?_⟩
  intro i hi
  have z := (Finset.mem_filter.mp (sub hi)).2
  have h := run_bound a x (List.replicate q false) i
  rw [List.length_replicate] at h
  unfold demand at z
  omega

/-- With one demand equal to one, every other triple has this bound. -/
theorem Can.barrier_two (w : Can 2 q d) (one : d A = 1)
    (out : A ∉ C) (card : C.card = 3) : 2*(q : ℤ)+1 ≤ ∑ i ∈ C, d i := by
  classical
  induction q generalizing d with
  | zero =>
    have z := w.zeros C
    have b : (C.card : ℤ) ≤ (∑ i ∈ C, d i) + ((C.filter (fun i => d i = 0)).card : ℤ) := by
      rw [show (C.card : ℤ) = ∑ _i ∈ C, (1 : ℤ) by simp, Finset.natCast_card_filter,
        ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have := w.nn i
      split <;> omega
    omega
  | succ q ih =>
    obtain ⟨f,g,wf,wg,p,leader⟩ := w.split A
    obtain ⟨fa,ga⟩ := leader one
    obtain ⟨e, we, eq⟩ := wf.reserve fa
    have b : 2*(q : ℤ)+2 ≤ ∑ i ∈ C, f i :=
      (we.triple card).trans (Finset.sum_le_sum fun i hi => (eq i (fun h => out (h ▸ hi))).le)
    have c := ih wg ga
    have z : (C.filter (fun i => d i = 0)).card ≤ 1 := by
      apply le_trans (Finset.card_le_card _ ) (we.zeros C)
      intro i hi
      obtain ⟨mem, zero⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨mem, ?_⟩
      rw [eq i (fun h => out (h ▸ mem))]
      have := p i
      omega
    have := p.total C
    omega

private theorem two_zeros (w : Can 3 q d) (pq : 2 ≤ q)
    (one : d A = 1) (out : A ∉ C) (card : C.card = 7)
    (z : 1 < (C.filter (fun i => d i = 0)).card) :
    4*(q : ℤ)+5 ≤ ∑ i ∈ C, d i := by
  classical
  obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp z
  obtain ⟨mj,zj⟩ := Finset.mem_filter.mp hj
  obtain ⟨mk,zk⟩ := Finset.mem_filter.mp hk
  obtain ⟨e,we,ej⟩ := w.reserve zj
  obtain ⟨r,wr,rk⟩ := we.reserve (show e k = 0 by rw [ej k ne.symm, zk])
  have eq : ∀ i, i ≠ j → i ≠ k → r i = d i := fun i n m => (rk i m).trans (ej i n)
  have ra := (eq A (fun h => out (h.symm ▸ mj)) (fun h => out (h.symm ▸ mk))).trans one
  have km : k ∈ C.erase j := Finset.mem_erase.mpr ⟨ne.symm, mk⟩
  have five : ((C.erase j).erase k).card = 5 := by
    rw [Finset.card_erase_of_mem km, Finset.card_erase_of_mem mj, card]
  obtain ⟨B, sub, size, avg⟩ := small_block (m := 2) d _ five (by decide)
  have bc : ∀ i ∈ B, i ∈ C ∧ i ≠ j ∧ i ≠ k := by
    intro i hi
    obtain ⟨nk,mem⟩ := Finset.mem_erase.mp (sub hi)
    obtain ⟨nj,mc⟩ := Finset.mem_erase.mp mem
    exact ⟨mc,nj,nk⟩
  have na : A ∉ B := fun h => out (bc _ h).1
  have h := wr.triple (C := insert A B) (by rw [Finset.card_insert_of_notMem na, size])
  have s : (∑ i ∈ B, r i) = ∑ i ∈ B, d i := Finset.sum_congr rfl fun i hi =>
    eq i (bc i hi).2.1 (bc i hi).2.2
  rw [Finset.sum_insert na, ra, s] at h
  rw [Finset.sum_erase_eq_sub km, Finset.sum_erase_eq_sub mj, zj, zk] at avg
  push_cast at avg
  omega

/-- With three slots and one distinguished demand of one, every seven
    other labels satisfy an improved necessary inequality. -/
theorem Can.barrier_three (w : Can 3 q d) (pq : 1 ≤ q) (one : d A = 1)
    (out : A ∉ C) (card : C.card = 7) : 4*(q : ℤ)+5 ≤ ∑ i ∈ C, d i := by
  classical
  induction q, pq using Nat.le_induction generalizing d with
  | base =>
    have b := w.last (insert A C)
    rw [Finset.sum_insert out, one, Finset.card_insert_of_notMem out, card] at b
    omega
  | succ q pq ih =>
    by_cases z : 1 < (C.filter (fun i => d i = 0)).card
    · exact two_zeros w (by omega) one out card z
    obtain ⟨f,g,wf,wg,p,leader⟩ := w.split A
    obtain ⟨fa,ga⟩ := leader one
    have b := wf.after_zero pq fa out card
    have c := ih wg ga
    have := p.total C
    omega

end P004.Three
