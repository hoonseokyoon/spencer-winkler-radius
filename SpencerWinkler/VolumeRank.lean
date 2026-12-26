/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.VolumeFree
public import SpencerWinkler.RankGame

@[expose] public section

/-!
Uniform integral estimates for the actual rounded rank game.
We use a fixed suffix of length h and send n to infinity first.
-/
namespace P004.Paper
open Rule Finset

variable {K L n t h E r m : ℕ}

theorem volume_degree (n E : ℕ) :
    n * volume n E ≤ (2*E+1) * volume n (E+1) := by
  have point (i : ℕ) (hi : i ∈ range (E+1)) :
      n * n.choose i ≤ E * n.choose i + (E+1) * n.choose (i+1) := by
    have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
    calc
      n * n.choose i ≤ ((n-i) + i) * n.choose i := Nat.mul_le_mul_right _ (by omega)
      _ = i * n.choose i + (i+1) * n.choose (i+1) := by
        rw [add_mul, mul_comm (n-i), ← Nat.choose_succ_right_eq, mul_comm (i+1), add_comm]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hi')
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi'))
  have p := sum_le_sum point
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at p
  have s : ∑ i ∈ range (E+1), n.choose (i+1) ≤ volume n (E+1) := by
    unfold volume
    rw [sum_range_succ' (Nat.choose n) (E+1)]
    exact Nat.le_add_right _ _
  rw [show 2*E+1 = E+(E+1) by omega, add_mul]
  exact p.trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (volume_mono_E n (Nat.le_succ E))) (Nat.mul_le_mul_left _ s))

theorem volume_shift (t h E : ℕ) :
    volume (t+h) (E+1) ≤ volume t (E+1) + h * volume (t+h) E := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.add_succ, volume_pascal, Nat.succ_mul]
    have a := volume_mono_n E (Nat.le_succ (t+h))
    have := Nat.mul_le_mul_left h a
    omega

theorem rankStep_round (p : ℕ → ℕ) (b : Bool) (e : ℕ) :
    let prev := if e = 0 then 0 else p (e-1)
    2 * rankStep p b e ≤ p e + prev + 1 ∧
      p e + prev ≤ 2 * rankStep p b e + 1 := by
  cases b <;> cases e <;> simp [rankStep, halfSide] <;> omega

theorem rankRun_volume (K : ℕ) (w : List Bool) (e : ℕ) :
    rankRun K w e * 2^w.length ≤ K * volume w.length e + (e+1) * 2^w.length ∧
    K * volume w.length e ≤ (rankRun K w e + (e+1)) * 2^w.length := by
  induction w using List.reverseRecOn generalizing e with
  | nil => simp [rankRun, volume_nil]
  | append_singleton w b ih =>
    obtain ⟨u,v⟩ := rankStep_round (rankRun K w) b e
    have u' := Nat.mul_le_mul_right (2^w.length) u
    have v' := Nat.mul_le_mul_right (2^w.length) v
    simp only [add_mul, mul_assoc, one_mul] at u' v'
    rw [rankRun_append]
    simp only [List.length_append, List.length_singleton, pow_succ', add_mul,
      mul_left_comm _ 2 (2^w.length)]
    cases e with
    | zero =>
      have ind := ih 0
      simp only [↓reduceIte, zero_mul, volume_zero, add_mul, one_mul, mul_one] at ind u' v' ⊢
      omega
    | succ e =>
      have ind := ih e
      have ind' := ih (e+1)
      rw [volume_pascal, mul_add]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_mul, one_mul] at ind ind' u' v' ⊢
      omega

theorem rankStep_le_self {p : ℕ → ℕ} (hp : Monotone p) (b : Bool) :
    rankStep p b ≤ p := by
  intro i
  conv_rhs => rw [← halfSide_add b (p i)]
  unfold rankStep
  apply Nat.add_le_add le_rfl
  split
  · exact Nat.zero_le _
  exact halfSide_mono _ (hp (Nat.sub_le _ _))

theorem rankRun_suffix_le (K : ℕ) (u v : List Bool) :
    rankRun K (u ++ v) ≤ rankRun K u := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b ih =>
    rw [← List.append_assoc, rankRun_append]
    exact (rankStep_le_self (rankRun_monotone _ _) b).trans ih

/-- The total residual allowance below layer e loses exactly the number
    of unprotected ranks in the inclusive e-prefix. -/
theorem rankStep_loss (p : ℕ → ℕ) (b : Bool) (e : ℕ) :
    (∑ i ∈ range (e+1), rankStep p b i) + halfSide (!b) (p e) =
    ∑ i ∈ range (e+1), p i := by
  induction e with
  | zero => simpa [rankStep] using halfSide_add b (p 0)
  | succ e ih =>
    rw [sum_range_succ, sum_range_succ p]
    rw [rankStep]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have := halfSide_add b (p (e+1))
    omega

theorem rankRun_one_spare {u : List Bool} (v : List Bool) (e : ℕ)
    (cap : rankRun K u e ≤ m) (long : (e+1)*m ≤ v.length) :
    rankRun K (u ++ v) e ≤ 1 := by
  have loss (s : List Bool) (hs : 2 ≤ rankRun K (u ++ s) e) :
      (∑ i ∈ range (e+1), rankRun K (u ++ s) i) + s.length ≤
      ∑ i ∈ range (e+1), rankRun K u i := by
    induction s using List.reverseRecOn with
    | nil => simp
    | append_singleton s b ih =>
      rw [← List.append_assoc, rankRun_append] at hs ⊢
      rw [List.length_append, List.length_singleton]
      have pr := hs.trans (rankStep_le_self (rankRun_monotone _ _) b e)
      have hh : 1 ≤ halfSide (!b) (rankRun K (u ++ s) e) := by
        cases b <;> simp [halfSide] <;> omega
      have := rankStep_loss (rankRun K (u ++ s)) b e
      have := ih pr
      omega
  by_contra! many
  have hi := sum_le_card_nsmul (range (e+1)) (rankRun K u) m (fun i hi =>
    (rankRun_monotone _ _ (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans cap)
  rw [card_range, smul_eq_mul] at hi
  have endpos : rankRun K (u ++ v) e ≤ ∑ i ∈ range (e+1), rankRun K (u ++ v) i :=
    single_le_sum (f := rankRun K (u ++ v)) (fun _ _ => Nat.zero_le _) (by simp)
  have := (loss v many).trans hi
  omega

end P004.Paper
