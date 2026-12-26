/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Range

@[expose] public section

/-!
Finite, integer-arithmetic certificates for the P004 stopping argument.
The first index of y represents rank 2. Only its first h entries are used.
-/
namespace P004

def pref (y : ℕ → ℤ) (a : ℕ) : ℤ :=
  ∑ i ∈ Finset.range a, y i

def Sorted (y : ℕ → ℤ) (h : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < h → y i ≤ y j

theorem prefix_average {a b : ℕ} {y : ℕ → ℤ} (hab : a ≤ b) (hy : Sorted y b) :
    (b : ℤ) * pref y a ≤ (a : ℤ) * pref y b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have prev := ih fun i j hij hj => hy i j hij (by omega)
    have bound : pref y a ≤ (a : ℤ) * y b := by
      calc
        _ ≤ ∑ _i ∈ Finset.range a, y b :=
          Finset.sum_le_sum fun i hi => hy i b (by have := Finset.mem_range.mp hi; omega) (by omega)
        _ = _ := by simp
    have step : pref y (b + 1) = pref y b + y b := Finset.sum_range_succ y b
    rw [step, Nat.cast_succ]
    linarith only [prev, bound]

theorem drop_first {a : ℕ} (ha : 0 < a) (y : ℕ → ℤ) :
    pref (fun i => y (i + 1)) (a - 1) = pref y a - y 0 := by
  cases a with
  | zero => omega
  | succ a =>
    unfold pref
    rw [Finset.sum_range_succ']
    simp

theorem drop_last {a : ℕ} (ha : 0 < a) (y : ℕ → ℤ) :
    pref y (a - 1) = pref y a - y (a - 1) := by
  cases a with
  | zero => omega
  | succ a =>
    unfold pref
    rw [Finset.sum_range_succ]
    simp

/-- Endpoint constraints from the two shortened lists. -/
theorem endpoint_average {m h : ℕ} {y : ℕ → ℤ}
    (hm : 0 < m) (hmh : m < h) (hy : Sorted y h) :
    ((h : ℤ) - 1) * pref y m ≤ ((h : ℤ) - m) * y 0 + ((m : ℤ) - 1) * pref y h ∧
    ((h : ℤ) - 1) * pref y m ≤ (m : ℤ) * (pref y h - y (h - 1)) := by
  have hh : 0 < h := by omega
  constructor
  · have hs : Sorted (fun i => y (i + 1)) (h - 1) :=
      fun i j hij hj => hy (i + 1) (j + 1) (by omega) (by omega)
    have p := prefix_average (a := m - 1) (by omega) hs
    rw [drop_first hm, drop_first hh, Int.ofNat_sub hm, Int.ofNat_sub hh] at p
    simp only [Nat.cast_succ, Nat.cast_zero, zero_add] at p
    linarith only [p]
  · have hs : Sorted y (h - 1) := fun i j hij hj => hy i j hij (by omega)
    have p := prefix_average (a := m) (by omega) hs
    rw [drop_last hh, Int.ofNat_sub hh] at p
    simpa using p

/-- Exact accounting. The three pieces are the survival margin, twice the
    top-k sum deficit, and the gap between the two prefix averages, scaled. -/
theorem accounting (m h D T Δ P Y : ℤ) :
    h * Δ - (2*m-h)*D =
      h*(2*P - (m*T-Δ-D)) + m*(h*T-2*(D+Y)) + 2*(m*Y-h*P) := by
  ring

theorem doubled_cutoff {m n E D T Δ : ℤ}
    (hD : D = T - (n-E)) (hΔ : Δ = m*n - (2*m+1)*E) :
    2*m*E - (m-1)*(n-T) = m*T - Δ - D := by
  rw [hD, hΔ]
  ring

/-- All inequalities are cross-multiplied. In particular B is twice the
    deficit at the stopping time, and R is 2h times the residual slack η. -/
structure Bounds (m h D T Δ Y : ℤ) (y : ℕ → ℤ) (size : ℕ) : Prop where
  delta_pos : 0 < Δ
  stop : (2*m-h)*D < h*Δ
  deficit : 0 ≤ h*T-2*(D+Y)
  weighted : m*(h*T-2*(D+Y)) < h*Δ - (2*m-h)*D
  lower : ∀ i < size, (h-m)*(T-2*y i) < (h-1)*Δ - (2*m-h-1)*D
  upper : ∀ i < size, m*(2*y i-T) < (h-1)*Δ - (2*m-h+1)*D

theorem rigidity {m h : ℕ} {D T n E Δ : ℤ} {y : ℕ → ℤ}
    (hm : 0 < m) (hmh : m < h) (h2 : h < 2*m)
    (hn : 0 ≤ D) (hD : D = T - (n-E)) (hΔ : Δ = m*n - (2*(m : ℤ)+1)*E)
    (hy : Sorted y h) (hs : 2*(D+pref y h) ≤ h*T)
    (hp : 2*(m : ℤ)*E - ((m : ℤ)-1)*(n-T) < 2*pref y m) :
    Bounds m h D T Δ (pref y h) y h := by
  have hmp : 0 < (m : ℤ) := by omega
  have hhp : 0 < (h : ℤ) := by omega
  rw [doubled_cutoff hD hΔ] at hp
  have p := prefix_average hmh.le hy
  have w : (m : ℤ)*(h*T-2*(D+pref y h)) < h*Δ - (2*(m : ℤ)-h)*D := by
    rw [accounting (P := pref y m) (T := T) (Y := pref y h)]
    linarith only [mul_lt_mul_of_pos_left hp hhp, p]
  have s : (2*(m : ℤ)-h)*D < h*Δ := by
    linarith only [w, mul_le_mul_of_nonneg_left hs hmp.le]
  have a := mul_lt_mul_of_pos_left hp (show 0 < (h : ℤ)-1 by omega)
  obtain ⟨l, u⟩ := endpoint_average hm hmh hy
  refine ⟨?_, s, by linarith only [hs], w, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_left _ hhp.le
    linarith only [s, mul_nonneg (show 0 ≤ 2*(m : ℤ)-h by omega) hn]
  · intro i hi
    have z := mul_le_mul_of_nonneg_left (hy 0 i (by omega) hi) (show 0 ≤ (h : ℤ)-m by omega)
    linarith only [z, l, a, mul_le_mul_of_nonneg_left hs (show 0 ≤ (m : ℤ)-1 by omega)]
  · intro i hi
    have z := mul_le_mul_of_nonneg_left (hy i (h-1) (by omega) (by omega)) hmp.le
    linarith only [z, u, a, mul_le_mul_of_nonneg_left hs hmp.le]

/-- The strengthened integer margin. Here S includes the first rank D. -/
def room (m h D T Δ S : ℤ) : ℤ :=
  h*(Δ-(m+1)) - (2*m-h)*D - m*(h*T-2*S)

theorem even_margin {m E n T P : ℤ} (odd : ∃ r : ℤ, m = 2*r+1)
    (hp : 2*m*E - (m-1)*(n-T) < 2*P) :
    2*m*E - (m-1)*(n-T) + 2 ≤ 2*P := by
  obtain ⟨r, hr⟩ := odd
  have fac : 2*m*E - (m-1)*(n-T) = 2*(m*E-r*(n-T)) := by rw [hr]; ring
  rw [fac] at hp ⊢
  omega

/-- At the stopping time h may equal m. No upper limit on h is needed. -/
theorem terminal_room {m h : ℕ} {D T n E Δ : ℤ} {y : ℕ → ℤ}
    (hmh : m ≤ h)
    (hD : D = T - (n-E)) (hΔ : Δ = m*n - (2*(m : ℤ)+1)*E)
    (hy : Sorted y h)
    (hp : 2*(m : ℤ)*E - ((m : ℤ)-1)*(n-T) + ((m : ℤ)+1) ≤ 2*pref y m) :
    0 ≤ room m h D T Δ (D + pref y h) := by
  have he := hp
  rw [doubled_cutoff hD hΔ] at he
  unfold room
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (h : ℤ) by omega),
    prefix_average hmh hy]

/-- A different doubled cutoff C is equivalent to translating Δ. -/
theorem terminal_margin {m h : ℕ} {D T n E Δ C : ℤ} {y : ℕ → ℤ}
    (hmh : m ≤ h) (hD : D = T - (n-E)) (hΔ : Δ = m*n - (2*(m : ℤ)+1)*E)
    (hy : Sorted y h)
    (hp : 2*(m : ℤ)*E - ((m : ℤ)-1)*(n-T) + C ≤ 2*pref y m) :
    0 ≤ (h : ℤ)*(Δ-C) - (2*(m : ℤ)-h)*D - (m : ℤ)*(h*T-2*(D+pref y h)) := by
  rw [doubled_cutoff hD hΔ] at hp
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (h : ℤ) by omega),
    prefix_average hmh hy]

/-- One step separates leader growth, split imbalance, and the sum lost
    when upper ranks change after sorting. -/
theorem room_step (m h D D' t Δ S S' c : ℤ) :
    room m h D t Δ S - room m h D' (t+1) Δ S' =
    (2*m-h)*(D'-D) + m*(h-2*c) + 2*m*(S+c-S') := by
  unfold room
  ring

/-- Any earlier point of the specified continuation inherits the bound. -/
theorem room_antitone {m h Δ : ℤ} {x S : ℕ → ℤ} {i T : ℕ}
    (hm : 0 ≤ m) (h2 : h ≤ 2*m)
    (hx : ∀ j < T, x j ≤ x (j+1))
    (hs : ∀ j < T, 2*(S (j+1)-S j) ≤ h) (hi : i ≤ T) :
    room m h (x T) T Δ (S T) ≤ room m h (x i) i Δ (S i) := by
  induction T, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ T _ ih =>
    have p := ih (fun j hj => hx j (by omega)) (fun j hj => hs j (by omega))
    apply le_trans _ p
    rw [Nat.cast_succ]
    apply sub_nonneg.mp
    rw [room_step (c := S (T+1)-S T)]
    have hz := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr (hx T (by omega)))
    have hb := mul_nonneg hm (sub_nonneg.mpr (hs T (by omega)))
    linarith only [hz, hb]

/-- Every strict minority shortfall costs at least one integer unit. -/
theorem split_loss {d : ℤ} {S c : ℕ → ℤ} {T : ℕ}
    (hz : S 0 = 0) (hc : ∀ i < T, c i ≤ d) (hs : ∀ i < T, S (i+1) ≤ S i + c i) :
    (((Finset.range T).filter (fun i => c i < d)).card : ℤ) ≤
      (∑ i ∈ Finset.range T, (d-c i)) ∧
    (∑ i ∈ Finset.range T, (d-c i)) ≤ d*T-S T := by
  constructor
  · rw [Finset.natCast_card_filter]
    apply Finset.sum_le_sum
    intro i hi
    have := hc i (Finset.mem_range.mp hi)
    split <;> omega
  · induction T with
    | zero => simp [hz]
    | succ T ih =>
      have p := ih (fun j hj => hc j (by omega)) (fun j hj => hs j (by omega))
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [p, hs T (by omega)]

theorem split_budget {m d Δ D : ℤ} {S c : ℕ → ℤ} {T : ℕ}
    (hm : 0 ≤ m) (hz : S 0 = 0) (hc : ∀ i < T, c i ≤ d)
    (hs : ∀ i < T, S (i+1) ≤ S i + c i)
    (hr : 0 ≤ room m (2*d) D T Δ (S T)) :
    2*m*(((Finset.range T).filter (fun i => c i < d)).card : ℤ) +
      (2*m-2*d)*D ≤ 2*d*(Δ-(m+1)) := by
  obtain ⟨a, b⟩ := split_loss hz hc hs
  unfold room at hr
  linarith only [hr, mul_le_mul_of_nonneg_left (a.trans b) hm]

/-- Compare any two nested blocks at the SAME state. -/
theorem nested_identity (m H h D t Δ P Y : ℤ) :
    H*room m h D t Δ (D+Y) - h*room m H D t Δ (D+P) = 2*m*(H*Y-h*P) := by
  unfold room
  ring

theorem nested_bounds {m D t Δ : ℤ} {H h : ℕ} {y : ℕ → ℤ}
    (hm : 0 ≤ m) (hH : 0 < H) (hlt : H < h) (hy : Sorted y h)
    (i : ℕ) (hi : i < h) :
    let G := (H : ℤ)*room m h D t Δ (D+pref y h) - h*room m H D t Δ (D+pref y H)
    0 ≤ G ∧
    2*m*((h : ℤ)-H)*(pref y h - h*y i) ≤ ((h : ℤ)-1)*G ∧
    2*m*H*((h : ℤ)*y i - pref y h) ≤ ((h : ℤ)-1)*G := by
  dsimp only
  rw [nested_identity]
  have hp : 0 ≤ 2*m := by omega
  obtain ⟨l, u⟩ := endpoint_average hH hlt hy
  refine ⟨mul_nonneg hp (sub_nonneg.mpr (prefix_average hlt.le hy)), ?_, ?_⟩
  · have z := mul_le_mul_of_nonneg_left (hy 0 i (by omega) hi) (show 0 ≤ (h : ℤ)-H by omega)
    have a := mul_le_mul_of_nonneg_left (show ((h : ℤ)-1) * pref y H ≤
      ((h : ℤ)-H)*y i + ((H : ℤ)-1)*pref y h by linarith only [z,l]) (show 0 ≤ (h : ℤ) by omega)
    linarith only [mul_le_mul_of_nonneg_left a hp]
  · have z := mul_le_mul_of_nonneg_left (hy i (h-1) (by omega) (by omega)) (show 0 ≤ (H : ℤ) by omega)
    have a := mul_le_mul_of_nonneg_left (show ((h : ℤ)-1) * pref y H ≤
      (H : ℤ)*(pref y h - y i) by linarith only [z,u]) (show 0 ≤ (h : ℤ) by omega)
    linarith only [mul_le_mul_of_nonneg_left a hp]

end P004
