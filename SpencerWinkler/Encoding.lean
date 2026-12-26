/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Statement
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Boundary checks for the output and halting conventions in B. -/
namespace P004.Paper

def Decodable {α : Type} (f : α → List Bool) : Prop :=
  ∀ (x y : α) (u v : List Bool), f x ++ u = f y ++ v → x = y ∧ u = v

theorem unary_decodable :
    Decodable (fun n : ℕ => List.replicate n true ++ [false]) := by
  intro x
  induction x with
  | zero =>
    intro y u v h
    cases y <;> simp [List.replicate_succ] at h ⊢
    exact h
  | succ x ih =>
    intro y u v h
    cases y with
    | zero => simp [List.replicate_succ] at h
    | succ y =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl,rfl⟩ := ih y u v h
      exact ⟨rfl,rfl⟩

theorem list_decodable {α : Type} {f : α → List Bool} (hf : Decodable f) :
    Decodable (pack f) := by
  have aux (x y : List α) (u v : List Bool) (size : x.length = y.length)
      (h : x.flatMap f ++ u = y.flatMap f ++ v) : x = y ∧ u = v := by
    induction x generalizing y with
    | nil =>
      cases y
      · exact ⟨rfl,h⟩
      · simp at size
    | cons a x ih =>
      cases y with
      | nil => simp at size
      | cons b y =>
        simp only [List.length_cons, Nat.succ.injEq] at size
        simp only [List.flatMap_cons, List.append_assoc] at h
        obtain ⟨rfl,h'⟩ := hf a b _ _ h
        obtain ⟨rfl,rfl⟩ := ih y size h'
        exact ⟨rfl,rfl⟩
  intro x y u v h
  unfold pack at h
  rw [List.append_assoc, List.append_assoc _ (y.flatMap f)] at h
  obtain ⟨size,tail⟩ := unary_decodable x.length y.length _ _ h
  exact aux x y u v size tail

theorem numeral_decodable : Decodable numeral := by
  intro n m u v h
  have one : Decodable (fun b : Bool => [b]) := by
    intro a b u v h
    exact List.cons.inj h
  obtain ⟨same,tail⟩ := list_decodable one n.bits m.bits u v h
  refine ⟨Nat.eq_of_testBit_eq ?_,tail⟩
  intro i
  rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, same]

theorem rational_decodable : Decodable ratBits := by
  intro x y u v h
  simp only [ratBits, List.append_assoc, List.cons_append, List.nil_append,
    List.cons.injEq, decide_eq_decide] at h
  obtain ⟨sg,rest⟩ := h
  obtain ⟨abs_eq,den_eq⟩ := numeral_decodable _ _ _ _ rest
  obtain ⟨den,tail⟩ := numeral_decodable _ _ _ _ den_eq
  exact ⟨Rat.ext (by omega) den,tail⟩

theorem duration_decodable :
    Decodable (fun a : Bool × ℚ => a.1 :: ratBits a.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ u v h
  obtain ⟨rfl,h'⟩ := List.cons.inj h
  obtain ⟨rfl,rfl⟩ := rational_decodable x y u v h'
  exact ⟨rfl,rfl⟩

theorem certificate_decodable : Decodable bits := by
  rintro ⟨x,p,r⟩ ⟨y,q,s⟩ u v h
  simp only [bits, List.append_assoc] at h
  obtain ⟨rfl,h'⟩ := rational_decodable x y _ _ h
  obtain ⟨rfl,h''⟩ := list_decodable duration_decodable p q _ _ h'
  obtain ⟨rfl,rfl⟩ := list_decodable (list_decodable rational_decodable) r s _ _ h''
  exact ⟨rfl,rfl⟩

theorem bits_injective : Function.Injective bits := by
  intro x y h
  exact (certificate_decodable x y [] [] (by simp [h])).1

theorem halt_persists {q s : ℕ} {m : TM q s} {u : Config q s}
    (h : m u.state u.head = none) (t : ℕ) : (tick m)^[t] u = u :=
  Function.iterate_fixed (by simp [tick, h]) t

end P004.Paper
