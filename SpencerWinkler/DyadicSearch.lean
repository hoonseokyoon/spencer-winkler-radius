/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Statement

@[expose] public section

/-! Exact monotone search with an explicitly bounded integer register.
    The origin is fixed; at step n the register records n fractional bits. -/
namespace P004.Paper.Search

def price (b : ℚ) (n q : ℕ) : ℚ := b + q / (2:ℚ)^n

def code (b : ℚ) (test : ℚ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let k := code b test n
    2*k + if test (price b (n+1) (2*k+1)) then 1 else 0

def lower (b : ℚ) (test : ℚ → Bool) (n : ℕ) := price b n (code b test n)

theorem code_small (b : ℚ) (test : ℚ → Bool) (n : ℕ) : code b test n < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code, pow_succ]
    split <;> omega

theorem lower_le (b : ℚ) (test : ℚ → Bool) (n : ℕ) : b ≤ lower b test n :=
  le_add_of_nonneg_right (by positivity)

theorem one_step (b : ℚ) (test : ℚ → Bool) (n : ℕ) :
    lower b test (n+1) =
      if test (lower b test n + 1/(2:ℚ)^(n+1))
      then lower b test n + 1/(2:ℚ)^(n+1) else lower b test n := by
  have split (k : ℕ) : price b (n+1) (2*k+1) = price b n k + 1/(2:ℚ)^(n+1) := by
    unfold price
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have even (k : ℕ) : price b (n+1) (2*k) = price b n k := by
    unfold price
    push_cast
    rw [pow_succ]
    field_simp
  unfold lower
  rw [code]
  rw [split]
  split
  · exact split _
  · exact even _

/-- An oracle only needs to be correct above the origin. -/
theorem bracket {b : ℚ} {v : ℝ} {test : ℚ → Bool}
    (hb : (b:ℝ) < v) (hu : v ≤ (b:ℝ)+1)
    (ht : ∀ q, b ≤ q → (test q = true ↔ (q:ℝ) < v)) (n : ℕ) :
    (lower b test n:ℝ) < v ∧ v ≤ (lower b test n:ℝ) + 1/(2:ℝ)^n := by
  induction n with
  | zero => simpa [lower,price,code] using And.intro hb hu
  | succ n ih =>
    rw [one_step]
    have eq : 1/(2:ℝ)^n = 2 * (1/(2:ℝ)^(n+1)) := by rw [pow_succ]; field_simp
    have ok := ht (lower b test n + 1/(2:ℚ)^(n+1))
      ((lower_le b test n).trans (le_add_of_nonneg_right (by positivity)))
    split
    · rename_i h
      have t := ok.mp h
      push_cast at t ⊢
      exact ⟨t,by linarith [ih.2]⟩
    · rename_i h
      have t := le_of_not_gt (mt ok.mpr h)
      push_cast at t
      exact ⟨ih.1,t⟩

end P004.Paper.Search
