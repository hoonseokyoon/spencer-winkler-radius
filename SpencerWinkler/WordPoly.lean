/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineStack
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Uniform bit algorithms on promise domains. The index type is ghost
    data; at run time there is only a single binary input. -/
namespace P004.Paper.Poly
abbrev W := List Bool

variable {I J : Type} {n : I → ℕ} {x y z : I → W}

def Bound (n f : I → ℕ) : Prop := ∃ d : ℕ, ∀ i, f i ≤ (n i + 2)^d
def packWord (x y : W) : W := x.flatMap (fun b => [true,b]) ++ false::y

theorem pack_length (x y : W) : (packWord x y).length = 2*x.length+1+y.length := by
  induction x with
  | nil => simp [packWord,Nat.add_comm]
  | cons b x ih => simp [packWord] at ih ⊢; omega

/-- At every iteration only the original input and the previous binary
    state may be inspected. The loop length is the length of a computed
    word. Intermediate word lengths must have a single polynomial bound. -/
abbrev Steps (t : I → W) := {p : I × ℕ // p.2 < (t p.1).length}

inductive P : {I : Type} → (I → ℕ) → (I → W) → (I → W) → Prop where
  | input {I : Type} {n : I → ℕ} {x : I → W} : P n x x
  | nil {I : Type} {n : I → ℕ} {x : I → W} : P n x (fun _ => [])
  | cons {I : Type} {n : I → ℕ} {x y : I → W} (b : Bool) : P n x y → P n x (fun i => b :: y i)
  | tail {I : Type} {n : I → ℕ} {x y : I → W} : P n x y → P n x (fun i => (y i).tail)
  | append {I : Type} {n : I → ℕ} {x y z : I → W} : P n x y → P n x z → P n x (fun i => y i ++ z i)
  | pair {I : Type} {n : I → ℕ} {x y z : I → W} : P n x y → P n x z → P n x (fun i => packWord (y i) (z i))
  | fst {I : Type} {n : I → ℕ} {x y z : I → W} : P n x (fun i => packWord (y i) (z i)) → P n x y
  | snd {I : Type} {n : I → ℕ} {x y z : I → W} : P n x (fun i => packWord (y i) (z i)) → P n x z
  | branch {I : Type} {n : I → ℕ} {x y : I → W} {b : I → Bool} : P n x (fun i => [b i]) →
      P (fun i : {i // b i = true} => n i.1) (fun i => x i.1) (fun i => y i.1) →
      P (fun i : {i // b i = false} => n i.1) (fun i => x i.1) (fun i => y i.1) →
      P n x y
  | empty {I : Type} {n : I → ℕ} {x y : I → W} : P n x y → P n x (fun i => [(y i).isEmpty])
  | head {I : Type} {n : I → ℕ} {x y : I → W} : P n x y → P n x (fun i => [(y i).headD false])
  | loop {I : Type} {n : I → ℕ} {x : I → W} {t : I → W} (u : I → ℕ → W) : P n x t → P n x (fun i => u i 0) →
      Bound (fun p : Steps t => n p.1.1) (fun p => (u p.1.1 p.1.2).length) →
      P (fun p : Steps t => n p.1.1)
        (fun p => packWord (x p.1.1) (u p.1.1 p.1.2))
        (fun p => u p.1.1 (p.1.2+1)) →
      P n x (fun i => u i (t i).length)
  | trans {I : Type} {n : I → ℕ} {x y z : I → W} : P n x y → P n y z → P n x z

namespace Bound
variable {a b : I → ℕ}
theorem mono (h : Bound n a) (f : ∀ i, b i ≤ a i) : Bound n b := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun i => (f i).trans (hd i)⟩
theorem input : Bound n n := ⟨1,fun _ => by simp⟩
theorem const (k : ℕ) : Bound n (fun _ => k) := by
  exact ⟨k,fun i => (Nat.lt_two_pow_self (n:=k)).le.trans
    (Nat.pow_le_pow_left (by omega) _)⟩
theorem sub (f : J → I) (h : Bound n a) :
    Bound (fun j => n (f j)) (fun j => a (f j)) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun j => hd (f j)⟩
theorem mul (ha : Bound n a) (hb : Bound n b) : Bound n (fun i => a i*b i) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  exact ⟨d+e,fun i => by rw [pow_add]; exact Nat.mul_le_mul (hd i) (he i)⟩
theorem add (ha : Bound n a) (hb : Bound n b) : Bound n (fun i => a i+b i) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨e,he⟩ := hb
  refine ⟨max d e + 1,fun i => ?_⟩
  have p := (hd i).trans (Nat.pow_le_pow_right (by omega) (le_max_left d e))
  have q := (he i).trans (Nat.pow_le_pow_right (by omega) (le_max_right d e))
  rw [pow_succ]
  exact le_trans (Nat.add_le_add p q) (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))
end Bound

abbrev BN (n : I → ℕ) (x : I → W) (a : I → ℕ) := P n x (fun i => (a i).bits)
abbrev UN (n : I → ℕ) (x : I → W) (a : I → ℕ) := P n x (fun i => List.replicate (a i) true)
abbrev PB (n : I → ℕ) (x : I → W) (a : I → Bool) := P n x (fun i => [a i])
abbrev Sized (n : I → ℕ) (x : I → W) := Bound n (fun i => (x i).length)

theorem P.congr (h : P n x y) (f : ∀ i, y i = z i) : P n x z := funext f ▸ h

theorem P.const (w : W) : P n x (fun _ => w) := by
  induction w with
  | nil => exact P.nil
  | cons b w ih => exact P.cons b ih

theorem P.sub (f : J → I) (h : P n x y) :
    P (fun j => n (f j)) (fun j => x (f j)) (fun j => y (f j)) := by
  induction h generalizing J with
  | input => exact .input
  | nil => exact .nil
  | cons b _ ih => exact .cons b (ih f)
  | tail _ ih => exact .tail (ih f)
  | append _ _ ih jh => exact .append (ih f) (jh f)
  | pair _ _ ih jh => exact .pair (ih f) (jh f)
  | fst _ ih => exact .fst (ih f)
  | snd _ ih => exact .snd (ih f)
  | @branch I n x y b _ _ _ ih jh kh =>
    exact .branch (ih f) (jh (fun j : {j // b (f j) = true} => ⟨f j.val,j.property⟩))
      (kh (fun j : {j // b (f j) = false} => ⟨f j.val,j.property⟩))
  | empty _ ih => exact .empty (ih f)
  | head _ ih => exact .head (ih f)
  | @loop I n x t u _ _ hs _ ih jh kh =>
    let g : Steps (fun j => t (f j)) → Steps t :=
      fun p => ⟨(f p.1.1,p.1.2),p.2⟩
    exact .loop (fun j => u (f j)) (ih f) (jh f) (hs.sub g) (kh g)
  | trans _ _ ih jh => exact .trans (ih f) (jh f)

theorem P.ite {c : I → Bool} (h : PB n x c) (u : P n x y) (v : P n x z) :
    P n x (fun i => if c i then y i else z i) := by
  apply P.branch h
  · exact (u.sub Subtype.val).congr (fun i => by simp [i.2])
  · exact (v.sub Subtype.val).congr (fun i => by simp [i.2])

theorem P.push {c : I → Bool} (h : PB n x c) (u : P n x y) :
    P n x (fun i => c i :: y i) := h.append u

theorem Sized.pair (a : Sized n y) (b : Sized n z) :
    Sized n (fun i => packWord (y i) (z i)) := by
  simp only [Sized,pack_length]
  exact (((Bound.const 2).mul a).add (Bound.const 1)).add b

theorem P.size (h : P n x y) (hx : Sized n x) : Sized n y := by
  induction h with
  | input => exact hx
  | nil => exact Bound.const 0
  | cons b _ ih => exact (ih hx).add (Bound.const 1)
  | tail _ ih => exact (ih hx).mono fun i => by simp
  | append _ _ ih jh => exact ((ih hx).add (jh hx)).mono fun i => by simp
  | pair _ _ ih jh => exact (ih hx).pair (jh hx)
  | fst _ ih => exact (ih hx).mono fun i => by rw [pack_length];omega
  | snd _ ih => exact (ih hx).mono fun i => by rw [pack_length];omega
  | @branch I n x y b _ _ _ _ ih jh =>
    obtain ⟨a,p⟩ := ih (hx.sub Subtype.val)
    obtain ⟨c,q⟩ := jh (hx.sub Subtype.val)
    refine ⟨max a c,fun i => ?_⟩
    cases hi : b i
    · exact (q ⟨i,hi⟩).trans (Nat.pow_le_pow_right (by simp) (le_max_right a c))
    · exact (p ⟨i,hi⟩).trans (Nat.pow_le_pow_right (by simp) (le_max_left a c))
  | empty | head => exact Bound.const 1
  | @loop I n x t u _ _ hs _ _ ih jh =>
    obtain ⟨a,p⟩ := ih hx
    obtain ⟨b,q⟩ := jh (Sized.pair (y:=fun p : Steps t => x p.1.1) (z:=fun p => u p.1.1 p.1.2) (hx.sub (fun p : Steps t => p.1.1)) hs)
    refine ⟨max a b,fun i => ?_⟩
    change (u i (t i).length).length ≤ _
    cases eq : (t i).length with
    | zero => exact (p i).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
    | succ k =>
      exact (q ⟨(i,k),by simp [eq]⟩).trans
        (Nat.pow_le_pow_right (by simp) (le_max_right ..))
  | trans _ _ ih jh => exact jh (ih hx)

theorem P.repeat (h : P n x y) (b : Bool) (hx : Sized n x) :
    P n x (fun i => List.replicate (y i).length b) := by
  refine P.loop (fun _ j => List.replicate j b) h .nil ?_ ?_
  · exact ((h.size hx).sub (fun p : Steps y => p.1.1)).mono
      (fun p => by rw [List.length_replicate]; exact p.2.le)
  · exact P.cons b (P.snd P.input)

theorem P.rev (h : P n x y) (hx : Sized n x) :
    P n x (fun i => (y i).reverse) := by
  let u (i : I) (j : ℕ) := packWord ((y i).drop j) (((y i).take j).reverse)
  suffices g : P n x (fun i => u i (y i).length) by
    exact (P.snd g).congr (fun i => by simp)
  refine P.loop u h ?_ ?_ ?_
  · exact (h.pair .nil).congr (by simp [u])
  · have s := (h.size hx).sub (fun p : Steps y => p.1.1)
    refine Sized.pair (y:=fun p : Steps y => (y p.1.1).drop p.1.2)
      (z:=fun p => ((y p.1.1).take p.1.2).reverse) ?_ ?_
    · exact s.mono (by intro p; simp)
    · exact s.mono (by intro p; simp)
  · let Y (p : Steps y) := (y p.1.1).drop p.1.2
    let Z (p : Steps y) := ((y p.1.1).take p.1.2).reverse
    have c : P (fun p : Steps y => n p.1.1) (fun p => packWord (x p.1.1) (u p.1.1 p.1.2))
        (fun p => packWord (Y p) (Z p)) := P.snd P.input
    refine (c.fst.tail.pair (c.fst.head.push c.snd)).congr ?_
    intro p
    have t := p.2
    unfold Y Z u
    rw [List.tail_drop, List.take_succ_eq_append_getElem t,List.reverse_append]
    simp [t]

end P004.Paper.Poly
