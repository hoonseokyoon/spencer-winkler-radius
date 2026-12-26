/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Fixed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-! Uniform control without a probability space. The integrated empirical
    histogram is a rounded heat solution. Exponential supersolutions give
    the Gaussian constant even for adaptive choices of the next bit. -/
namespace P004.Paper.Transfer
noncomputable section
open Real

def envelope (K : ℕ) (x : ℝ) (t e : ℕ) : ℝ :=
  (K:ℝ)/(2*x) * exp (x*(2*e-t) + t*(x^2/2))

theorem envelope_step (K : ℕ) {x : ℝ} (hx : 0 < x) (t e : ℕ) :
    envelope K x t e + envelope K x t (e+1) ≤ 2 * envelope K x (t+1) (e+1) := by
  let s := x*(2*((e:ℝ)+1)-(t+1)) + t*(x^2/2)
  have a : x*(2*e-t) + t*(x^2/2) = s + -x := by unfold s; ring
  have b : x*(2*((e:ℝ)+1)-t) + t*(x^2/2) = s + x := by unfold s; ring
  have c : x*(2*((e:ℝ)+1)-(t+1)) + ((t:ℝ)+1)*(x^2/2) = s + x^2/2 := by unfold s; ring
  have h := cosh_le_exp_half_sq x
  rw [cosh_eq] at h
  have u : exp (-x) + exp x ≤ 2 * exp (x^2/2) := by linarith
  have v := mul_le_mul_of_nonneg_left u
    (show 0 ≤ (K:ℝ)/(2*x) * exp s by positivity)
  unfold envelope
  push_cast
  rw [a,b,c,exp_add,exp_add s x,exp_add s (x^2/2)]
  linarith only [v]

theorem heat (K : ℕ) {x : ℝ} (hx : 0 < x) (w : List Bool) (e : ℕ) :
    (area (rankRun K w) e : ℝ) ≤ e + envelope K x w.length e := by
  induction w using List.reverseRecOn generalizing e with
  | nil =>
    have a : (area (rankRun K []) e:ℝ) = e * (K:ℝ) := by simp [rankRun,area]
    rw [a]
    simp only [List.length_nil,envelope,Nat.cast_zero,sub_zero,zero_mul,add_zero]
    have f := Real.add_one_le_exp (x * (2*e))
    have m := mul_le_mul_of_nonneg_left (show x*(2*e) ≤ exp (x*(2*e)) by linarith)
      (show 0 ≤ (K:ℝ)/(2*x) by positivity)
    have p : (K:ℝ)/(2*x) * (x*(2*e)) = e * (K:ℝ) := by field_simp
    exact (p.symm.le.trans m).trans (le_add_of_nonneg_left (by positivity))
  | append_singleton w b ih =>
    rw [rankRun_append,List.length_append,List.length_singleton]
    cases e with
    | zero =>
      simp only [area,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_add]
      unfold envelope; positivity
    | succ e =>
      have a : 2 * area (rankStep (rankRun K w) b) (e+1) ≤
          area (rankRun K w) e + area (rankRun K w) (e+1) + 1 := by
        rw [area_step,show area (rankRun K w) (e+1) = area (rankRun K w) e +
          rankRun K w e from Finset.sum_range_succ ..]
        cases b <;> simp [halfSide] <;> omega
      have f := (Nat.cast_le (α:=ℝ)).mpr a
      have g := ih (e+1)
      push_cast at f g ⊢
      linarith only [f,g,ih e,envelope_step K hx w.length e]

variable {K n : ℕ} {x : ℝ}

theorem barrier {t e : ℕ} (hx : 0 < x) (hk : 0 < K)
    (h : log K ≤ n*(x^2/2)) (ht : t ≤ n) (he : 2*(e:ℝ) ≤ t-x*n) :
    envelope K x t e ≤ 1/(2*x) := by
  have ht' : (t:ℝ) ≤ n := by exact_mod_cast ht
  have u : log K + (x*(2*e-t) + t*(x^2/2)) ≤ 0 := by
    linarith only [h,mul_le_mul_of_nonneg_left he hx.le,
      mul_le_mul_of_nonneg_right ht' (sq_nonneg x)]
  have v := exp_le_exp.mpr u
  rw [exp_zero, exp_add, exp_log (Nat.cast_pos.mpr hk)] at v
  unfold envelope
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right v (by positivity)

theorem wall (hx : 0 < x) (hk : 0 < K) (h : log K ≤ n*(x^2/2))
    {w : List Bool} (ht : w.length ≤ n) (m : ℕ) (hm : m ≤ K) :
    Y K w m ≤ m*(x*n + 2) + 2*(n+1/(2*x)) := by
  by_cases hc : (w.length:ℝ) < x*n
  · have t := Int.cast_le (R:=ℝ) |>.mpr (line_le (rankRun_monotone K w) (occupied w hm) 0)
    simp [line,area] at t
    have tz : (0:ℝ) ≤ best (rankRun K w) m := by exact_mod_cast t
    unfold Y
    linarith [mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg (α:=ℝ) m),
      show 0 ≤ 1/(2*x) by positivity]
  let e := ⌊((w.length:ℝ)-x*n)/2⌋₊
  have hn : 0 ≤ ((w.length:ℝ)-x*n)/2 := by linarith
  have he : 2*(e:ℝ) ≤ w.length-x*n := by unfold e; linarith [Nat.floor_le hn]
  have le : (w.length:ℝ) ≤ x*n + 2 + 2*e := by
    unfold e; linarith [Nat.lt_floor_add_one (((w.length:ℝ)-x*n)/2)]
  have te : (e:ℝ) ≤ n := by
    have t : (w.length:ℝ) ≤ n := by exact_mod_cast ht
    linarith [show 0 ≤ x*n by positivity]
  have f := heat K hx w e
  have g := barrier hx hk h ht he
  have t := Int.cast_le (R:=ℝ) |>.mpr (line_le (rankRun_monotone K w) (occupied w hm) e)
  unfold line at t
  push_cast at t
  unfold Y
  linarith only [f,g,t,te,mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) m)]

theorem floorwall (w : List Bool) (m : ℕ) (hm : m ≤ K) : -(w.length:ℝ) ≤ Y K w m := by
  induction w using List.reverseRecOn with
  | nil => simp [Ynil K m hm]
  | append_singleton w b ih =>
    have hu := (Yraw w hm b).1
    rw [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    have : -1 ≤ δ b m := by unfold δ;split_ifs <;> norm_num
    linarith

theorem unbounded_sandwich (hx : 0 < x) (h : log K ≤ n*(x^2/2))
    {w : List Bool} (ht : w.length = n) {m : ℕ} (hpos : 0 < m) (hm : m ≤ K) :
    Sandwiched (Y K w) (total (state 0 (unitPath w))) m (x*n + 2)
      ((2*n + 1/(2*x))/m) := by
  have hm' : (0:ℝ) < m := by positivity
  refine sandwich hm (Or.inl rfl) (by positivity) (by positivity) w ?_
  intro u hu
  rw [ht] at hu
  have ht' : (u.length:ℝ) ≤ n := by exact_mod_cast hu
  have a := wall hx (hpos.trans_le hm) h hu m hm
  have c := (total_bounds (unit_legal u) m).1
  rw [unit_time] at c
  have z : 0 ≤ total (state 0 (unitPath u)) m := Finset.sum_nonneg
    (fun i _ => state_nonneg (unit_legal u) i)
  have l := floorwall u m hm
  have r := mul_div_cancel₀ (2*n + 1/(2*x)) hm'.ne'
  unfold lower upper
  constructor <;> linarith [show 0 ≤ 1/(2*x) by positivity]

variable {L d : ℕ} {v : ℝ}

theorem distant (hv : Value L v) (hd : Distance L n K d) (hx : 0 < x)
    (h : log K ≤ n*(x^2/2)) {m : ℕ} (hl : L+1 ≤ m) (hm : m ≤ K) :
    ((1-v)/2 - (L+1:ℝ)*x/2 - (3*L+2:ℝ)/m) * n -
      ((L+1:ℝ)*(m-(L+1:ℝ)+2)+(3*L+2:ℝ)*(1/(2*x))/m)/2 ≤ d := by
  obtain ⟨u,hu,he⟩ := distance_at hd
  have b := unbounded_sandwich hx h hu (by omega) hm
  have p := (b L (by omega)).1
  have q := (b (L+1) hl).2
  rw [total_succ,Ydiff u hd.1,he,hu,state_zero] at q
  rw [state_zero] at p
  have r := value_bound hv (u:=u)
  rw [hu] at r
  unfold upper at q
  unfold lower at p
  push_cast at q
  simp only [div_eq_mul_inv] at p q ⊢
  linarith only [p,q,r]

open Filter
theorem large (hv : Value L v) (hx : 0 < x) {e : ℝ}
    (he : e < (1-v)/2 - (L+1:ℝ)*x/2) :
    ∃ m : ℕ, L < m ∧ ∀ᶠ n : ℕ in atTop,
      ∀ K : ℕ, m ≤ K → log K ≤ n*(x^2/2) →
      ∀ d, Distance L n K d → e*n < d := by
  let g := (1-v)/2 - (L+1:ℝ)*x/2
  have hge : 0 < g-e := sub_pos.mpr he
  obtain ⟨m0,hm0⟩ := exists_nat_gt ((3*L+2:ℝ)/(g-e))
  let m := m0+L+1
  have hml : L < m := by unfold m;omega
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hml
  have lg : (3*L+2:ℝ)/(g-e) < m :=
    hm0.trans_le (Nat.cast_le.mpr (by unfold m; omega))
  have gap : 0 < g - (3*L+2:ℝ)/m - e := by
    have h1 := (div_lt_iff₀ hge).mp lg
    have h2 := (div_lt_iff₀ hp).mpr
      (show (3*L+2:ℝ) < (g-e)*m by linarith)
    linarith
  let c := ((L+1:ℝ)*(m-(L+1:ℝ)+2)+(3*L+2:ℝ)*(1/(2*x))/m)/2
  obtain ⟨N,hN⟩ := exists_nat_gt (c / (g - (3*L+2:ℝ)/m - e))
  refine ⟨m,hml,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro K hk h d hd
  have b := distant hv hd hx h hml hk
  have r := (div_lt_iff₀ gap).mp (hN.trans_le (Nat.cast_le.mpr hn))
  change (g - (3*L+2:ℝ)/m) * n - c ≤ (d:ℝ) at b
  linarith only [b,r]

end
end P004.Paper.Transfer
