/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.PolyInt
public import SpencerWinkler.BitNat

@[expose] public section

/-! Polynomial-time normalized rational arithmetic with a signed numerator.
    The reduction by gcd is exact even for a negative numerator. -/
namespace P004.Paper.Poly
variable {I : Type} {n : I → ℕ} {x : I → W} {a : I → ℤ} {u : I → ℕ} {p q : I → ℚ}

theorem PQ.normal (nn : PI n x a) (nd : BN n x u) (nz : ∀ i, u i ≠ 0) (s : Sized n x) :
    PQ n x (fun i => Rat.normalize (a i) (u i) (nz i)) := by
  let d (i : I) := (a i).natAbs.gcd (u i)
  have b := nn.magnitude s
  have g : BN n x d := b.gcd nd s
  apply PQ.build _ _ s
  · simp only [Rat.num_normalize]
    apply PI.parts
    · refine (nn.negative s).congr ?_
      intro i
      have h : (0:ℤ) < d i := by exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (nz i))
      have e : a i < 0 ↔ a i / ↑(d i) < 0 := by
        exact ⟨fun t => Int.ediv_neg_of_neg_of_pos t h,
          fun t => lt_of_not_ge (fun ge => t.not_ge (Int.ediv_nonneg ge h.le))⟩
      simp [e,d] at *
    · refine (b.div g s).same ?_
      intro i
      have dvd : ↑(d i) ∣ a i := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
      rw [Int.natAbs_ediv_of_dvd dvd,Int.natAbs_natCast]
  · simp only [Rat.den_normalize]
    exact nd.div g s

theorem PQ.add (h : PQ n x p) (k : PQ n x q) (s : Sized n x) :
    PQ n x (fun i => p i + q i) := by
  simp only [Rat.add_def]
  exact PQ.normal ((h.num.mul (PI.nat k.den) s).add (k.num.mul (PI.nat h.den) s) s)
    (h.den.mul k.den s) _ s

theorem PQ.sub (h : PQ n x p) (k : PQ n x q) (s : Sized n x) :
    PQ n x (fun i => p i - q i) := by
  simp only [Rat.sub_def]
  exact PQ.normal ((h.num.mul (PI.nat k.den) s).sub (k.num.mul (PI.nat h.den) s) s)
    (h.den.mul k.den s) _ s

theorem PQ.mul (h : PQ n x p) (k : PQ n x q) (s : Sized n x) :
    PQ n x (fun i => p i * q i) := by
  simp only [Rat.mul_def]
  exact PQ.normal (h.num.mul k.num s) (h.den.mul k.den s) _ s

theorem PQ.div (h : PQ n x p) (k : PQ n x q) (s : Sized n x) :
    PQ n x (fun i => p i / q i) := by
  simp only [Rat.div_def]
  exact h.mul (k.inv s) s

theorem PQ.lt (h : PQ n x p) (k : PQ n x q) (s : Sized n x) :
    PB n x (fun i => decide (p i < q i)) := by
  exact ((PQ.sub h k s).num.negative s).congr (fun i => by simp [Rat.num_neg])

theorem PQ.le (h : PQ n x p) (k : PQ n x q) (s : Sized n x) :
    PB n x (fun i => decide (p i ≤ q i)) := by
  refine ((k.lt h s).ite (P.const [false]) (P.const [true])).congr ?_
  intro i
  by_cases hp : q i < p i
  · simp [hp,hp.not_ge]
  · simp [hp,not_lt.mp hp]

theorem operations : MathOps where
  add := PQ.add
  sub := PQ.sub
  mul := PQ.mul
  div := PQ.div
  lt := PQ.lt
  le := PQ.le
  uadd h k _ := UN.add h k
  usub := UN.sub
  umul := UN.mul
  ule h k s := (BN.of_unary h s).le (BN.of_unary k s) s
  ult h k s := (BN.of_unary h s).lt (BN.of_unary k s) s
  ueq h k s := (BN.of_unary h s).eq (BN.of_unary k s) s
  odd h s := ((BN.of_unary h s).mod (BN.const 2) s).eq (BN.const 1) s

end P004.Paper.Poly
