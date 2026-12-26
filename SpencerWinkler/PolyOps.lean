/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.PolyData

@[expose] public section

namespace P004.Paper.Poly

/-- Complexity claims for elementary operations used in the synthesis.
    Implementations are kept separate from the row invariants. -/
structure MathOps : Prop where
  add : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℚ}, PQ n x a → PQ n x b →
    Sized n x → PQ n x (fun i => a i + b i)
  sub : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℚ}, PQ n x a → PQ n x b →
    Sized n x → PQ n x (fun i => a i - b i)
  mul : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℚ}, PQ n x a → PQ n x b →
    Sized n x → PQ n x (fun i => a i * b i)
  div : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℚ}, PQ n x a → PQ n x b →
    Sized n x → PQ n x (fun i => a i / b i)
  lt : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℚ}, PQ n x a → PQ n x b →
    Sized n x → PB n x (fun i => decide (a i < b i))
  le : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℚ}, PQ n x a → PQ n x b →
    Sized n x → PB n x (fun i => decide (a i ≤ b i))
  uadd : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℕ}, UN n x a → UN n x b →
    Sized n x → UN n x (fun i => a i + b i)
  usub : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℕ}, UN n x a → UN n x b →
    Sized n x → UN n x (fun i => a i - b i)
  umul : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℕ}, UN n x a → UN n x b →
    Sized n x → UN n x (fun i => a i * b i)
  ult : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℕ}, UN n x a → UN n x b →
    Sized n x → PB n x (fun i => decide (a i < b i))
  ule : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℕ}, UN n x a → UN n x b →
    Sized n x → PB n x (fun i => decide (a i ≤ b i))
  ueq : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℕ}, UN n x a → UN n x b →
    Sized n x → PB n x (fun i => decide (a i = b i))
  odd : ∀ {I : Type} {n : I → ℕ} {x : I → W} {a : I → ℕ}, UN n x a →
    Sized n x → PB n x (fun i => decide (a i % 2 = 1))

end P004.Paper.Poly
