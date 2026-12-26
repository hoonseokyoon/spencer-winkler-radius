/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineScan

@[expose] public section

/-! Output extraction and uniform polynomial compilation. The simulator
    drains the designated stack in reverse into a contiguous tagged prefix,
    writes literal bits, places a blank, and returns to the first bit. -/
namespace P004.Paper.Machine
open Tape
namespace Sim
variable {I X Q : Type}

def digits (bs : List Bool) : Strip I X := bs.map fun b => some (.inl b)

variable [DecidableEq I] (p : Program I X Q)

theorem rewind (l : List Bool) (r : Strip I X) :
    Goes (rules p) (behind .rewind (digits l ++ [none]) r) (l.length+1)
      (ahead .done [none] (digits l.reverse ++ r)) := by
  induction l generalizing r with
  | nil => exact Goes.single rfl
  | cons a l ih =>
    have h : Tape.step (rules p) (behind .rewind (digits (a :: l) ++ [none]) r) =
        behind .rewind (digits l ++ [none]) (some (.inl a) :: r) := rfl
    have g := (Goes.single h).trans (ih (some (.inl a) :: r))
    simpa [digits, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using g

theorem done (bs : List Bool) (z : Strip I X) :
    Done (rules p) (ahead .done [none] (digits bs ++ (none :: z))) bs := by
  have h : (digits (I := I) (X := X) bs ++ (none :: z)).headD none ::
      (digits bs ++ (none :: z)).tail = digits bs ++ (none :: z) := by cases bs <;> rfl
  unfold Done
  dsimp only [ahead]
  rw [h,rules]
  have len : (digits (I := I) (X := X) bs).length = bs.length := by simp [digits]
  rw [← len, List.take_left]
  refine ⟨rfl,rfl,?_⟩
  simp [List.getD]

theorem clean_head (r : Cells I X) (hc : clean r) (z : Strip I X) (hz : z.headD none = none) :
    rules p .emit ((enc r ++ z).headD none) = some (.rewind,none,false) := by
  cases r with
  | nil => rw [show enc ([] : Cells I X) ++ z = z by rfl,hz]; rfl
  | cons a r =>
    rcases a with _|(_|_|b)
    · rfl
    · rfl
    · rfl
    · exact False.elim (hc b List.mem_cons_self)

theorem emit (l bs : List Bool) (z : Strip I X)
    (hz : rules p .emit (z.headD none) = some (.rewind,none,false)) :
    ∃ y, Goes (rules p) (ahead .emit (digits l ++ [none]) (enc (marked bs) ++ z))
      (l.length+2*bs.length+2) y ∧ Done (rules p) y (l.reverse ++ bs) := by
  induction bs generalizing l with
  | nil =>
    have h : Tape.step (rules p) (ahead .emit (digits l ++ [none]) (enc (marked []) ++ z)) =
        behind .rewind (digits l ++ [none]) (none :: z.tail) := by
      change Tape.step _ (ahead _ _ z) = _
      simp only [Tape.step,ahead,hz]
    refine ⟨_, ((Goes.single h).trans (rewind p l _)).mono (by simp; omega), ?_⟩
    rw [List.append_nil]
    exact done p _ _
  | cons a bs ih =>
    have h : Tape.step (rules p)
        (ahead .emit (digits l ++ [none]) (enc (marked (a :: bs)) ++ z)) =
        ahead .emit (digits (a :: l) ++ [none]) (enc (marked bs) ++ z) := rfl
    obtain ⟨y,g,d⟩ := ih (a :: l)
    refine ⟨y, ((Goes.single h).trans g).mono (by simp; omega), ?_⟩
    simpa using d

def dumpTime (m n : ℕ) := (n+1)*(4*m+3)+2*m+2

theorem dump (q : Q) (hq : p.op q = .halt) (m : ℕ)
    (xs : List X) (bs : List Bool) (r : Cells I X) (z : Strip I X)
    (h : bank p r p.io = xs) (hc : clean r) (hz : z.headD none = none)
    (hr : r.length ≤ m) (hs : bs.length + xs.length ≤ m) :
    ∃ y, Goes (rules p) (home q (enc (marked bs ++ r) ++ z))
      (dumpTime m xs.length) y ∧ Done (rules p) y (xs.reverse.map p.write ++ bs) := by
  induction xs generalizing bs r z with
  | nil =>
    have s : Tape.step (rules p) (home q (enc (marked bs ++ r) ++ z)) =
        ahead (.seek q) [none] (enc (marked bs ++ r) ++ z) := by
      simp [Tape.step,home,rules,hq]
    obtain ⟨z',hz',g⟩ := scan p q [] (marked bs ++ r) z hz
    simp only [target,hq,List.length_nil,zero_add,List.reverse_nil,show enc ([] : Cells I X) = []
      by rfl, List.nil_append,bank_marked,h,List.head?_nil,erase_marked] at g
    let r' := erase p p.io r
    have u : Tape.step (rules p) (returned q none (enc (marked bs ++ r') ++ z')) =
        ahead .emit [none] (enc (marked bs) ++ (enc r' ++ z')) := by
      simp [Tape.step,returned,rules,hq,enc]
    have hit := ((Goes.single s).trans g).trans (Goes.single u)
    obtain ⟨y,gy,dy⟩ := emit p [] bs _ (clean_head p r' (clean_erase p _ _ hc) z' hz')
    refine ⟨y,(hit.trans gy).mono ?_,dy⟩
    simp [marked, dumpTime] at hs ⊢
    omega
  | cons x xs ih =>
    have s : Tape.step (rules p) (home q (enc (marked bs ++ r) ++ z)) =
        ahead (.seek q) [none] (enc (marked bs ++ r) ++ z) := by
      simp [Tape.step,home,rules,hq]
    obtain ⟨z',hz',g⟩ := scan p q [] (marked bs ++ r) z hz
    simp only [target,hq,List.length_nil,zero_add,List.reverse_nil,show enc ([] : Cells I X) = []
      by rfl, List.nil_append,bank_marked,h,List.head?_cons,erase_marked] at g
    let r' := erase p p.io r
    have u : Tape.step (rules p) (returned q (some x) (enc (marked bs ++ r') ++ z')) =
        home q (enc (marked (p.write x :: bs) ++ r') ++ z') := by
      simp [Tape.step,returned,rules,hq,home,behind,marked,enc]
    have hit := ((Goes.single s).trans g).trans (Goes.single u)
    have h' : bank p r' p.io = xs := by simp [r',bank_erase,h]
    have hr' : r'.length ≤ m := by simpa [r',erase_length]
    obtain ⟨y,gy,dy⟩ := ih (p.write x :: bs) r' z' h' (clean_erase p _ _ hc)
      hz' hr' (by simp at hs ⊢; omega)
    refine ⟨y,(hit.trans gy).mono ?_,by simpa using dy⟩
    simp only [marked, dumpTime, List.length_append, List.length_map, List.length_cons,
      Nat.add_mul, Nat.one_mul] at hs ⊢
    omega

theorem simulate_output (L t : ℕ) (out : List Bool) (hl : 0 < L)
    (h : p.outputs L t out) :
    ∃ y, Goes (rules p) (initial .initial L) (20*(L+t+2)^2) y ∧ Done (rules p) y out := by
  let s := p.step^[t] (p.start, p.input L)
  have halt : p.op s.1 = .halt := h.1
  obtain ⟨r,z,hz,hc,hr,e,g⟩ := simulate p L t hl
  have le : (bank p r p.io).length ≤ L+t := (bank_length p r p.io).trans hr
  obtain ⟨y,gy,dy⟩ := dump p s.1 halt (L+t) (bank p r p.io) [] r z rfl hc hz hr (by simpa)
  refine ⟨y, (g.trans gy).mono ?_, ?_⟩
  · unfold runtime dumpTime
    have a := Nat.mul_le_mul_right (4*(L+t)+3) (Nat.succ_le_succ le)
    nlinarith
  · rw [← h.2]
    rw [List.append_nil,e] at dy
    exact dy

end Sim

open Sim
variable {I X Q : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Q]

/-- Uniform simulation by one fixed finite-alphabet, one-tape machine.
    A successful stack computation of at most t instructions has halted
    with the requested output, including the blank, by 20(L+t+2)^2. -/
theorem Program.compile (p : Program I X Q) :
    ∃ q s : ℕ, ∃ m : TM q s, ∀ L t : ℕ, ∀ out : List Bool, 0 < L →
      p.outputs L t out → Prints m L (20*(L+t+2)^2) out := by
  refine ⟨_, _, Tape.code .initial (rules p), ?_⟩
  intro L t out hl h
  obtain ⟨y, ⟨k, hk, he⟩, hy⟩ := simulate_output p L t out hl h
  apply Tape.compiled _ hk
  rw [he]
  exact hy


end P004.Paper.Machine
