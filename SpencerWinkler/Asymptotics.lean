/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Pressure
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! From finite inequalities to the exact radius. All length filters are
    cofinite, except where a strictly increasing subsequence is specified. -/
namespace P004.Paper.Transfer
noncomputable section
open Real Filter Topology
variable {L : ℕ} {v e R r : ℝ} {N K : ℕ → ℕ}

theorem eventually_mul {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c < a * n := by
  obtain ⟨t,ht⟩ := exists_nat_gt (c/a)
  filter_upwards [eventually_ge_atTop t] with n hn
  rw [mul_comm]
  exact (div_lt_iff₀ ha).mp (ht.trans_le (Nat.cast_le.mpr hn))

theorem rate_of_pow :
    AtLeast id (fun n => 2 ^ ⌊R*n⌋₊) R := by
  intro r h
  filter_upwards [eventually_mul (sub_pos.mpr h) 1,eventually_gt_atTop 0] with n hn hp
  have lg : 0 < log 2 := log_pos (by norm_num)
  unfold rate
  rw [id_eq, Nat.cast_pow, Nat.cast_ofNat, log_pow,lt_div_iff₀ (by positivity)]
  have t : r*n < ⌊R*n⌋₊ := by linarith [Nat.lt_floor_add_one (R*n)]
  linarith only [mul_lt_mul_of_pos_right t lg]

theorem growing (hr : 0 < R) :
    Tendsto (fun n : ℕ => 2 ^ ⌊R*n⌋₊ : ℕ → ℕ) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_mul hr k] with n hn
  have h : k ≤ ⌊R*n⌋₊ := Nat.le_floor hn.le
  exact h.trans (Nat.lt_two_pow_self (n:=⌊R*n⌋₊)).le

theorem achievable (hv : Value L v) (he : 0 ≤ e) (hep : e < (1-v)/2)
    (hr : 0 < R) (hb : R < 2*((1-v)/2-e)^2 / (((L:ℝ)+1)^2 * log 2)) :
    Good .sw L e id (fun n => 2 ^ ⌊R*n⌋₊) := by
  have lg : 0 < log 2 := log_pos (by norm_num)
  let x := √(2*R*log 2)
  have hx : 0 < x := by unfold x; positivity
  have sq : x^2 = 2*R*log 2 := Real.sq_sqrt (by positivity)
  have h := (lt_div_iff₀ (by positivity)).mp hb
  have l : e < (1-v)/2 - (L+1:ℝ)*x/2 := by
    have t : ((L+1:ℝ)*x)^2 < (2*((1-v)/2-e))^2 := by
      rw [mul_pow _ x,sq]; linarith only [h]
    have p : (L+1:ℝ)*x < 2*((1-v)/2-e) := by
      by_contra! bad
      exact (not_le.mpr t) (pow_le_pow_left₀ (by linarith) bad 2)
    linarith
  obtain ⟨m,hml,b⟩ := large hv hx l
  filter_upwards [b,(growing hr).eventually (eventually_ge_atTop m)] with n hg hk
  let k : ℕ := 2 ^ ⌊R*n⌋₊
  have c : log k ≤ n*(x^2/2) := by
    unfold k
    rw [Nat.cast_pow, Nat.cast_ofNat,log_pow,sq]
    have h1 := Nat.floor_le (show 0 ≤ R*n by positivity)
    linarith only [mul_le_mul_of_nonneg_right h1 lg.le]
  obtain ⟨d,hd⟩ := distance_exists (n:=n) (hml.trans_le hk)
  exact (distance_iff hd _).mpr ((Nat.floor_lt (mul_nonneg he (Nat.cast_nonneg n))).mpr
    (hg k hk c d hd))

theorem protect (hR : AtLeast N K R) (hN : StrictMono N)
    (hr : r < R) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ t in atTop, k * 2 ^ ⌊r*N t⌋₊ ≤ K t ∨ r < 0 := by
  by_cases hn : r < 0
  · exact Eventually.of_forall fun _ => Or.inr hn
  have lg : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨s,hs,hs'⟩ := exists_between hr
  filter_upwards [hR s hs',hN.tendsto_atTop.eventually (eventually_gt_atTop 0),
    hN.tendsto_atTop.eventually (eventually_mul (mul_pos (sub_pos.mpr hs) lg) (log k))]
    with t ht hp he
  left
  unfold rate at ht
  have u := (lt_div_iff₀ (by positivity)).mp ht
  have f := Nat.floor_le (mul_nonneg (not_lt.mp hn) (Nat.cast_nonneg (α:=ℝ) (N t)))
  have v : log ((k:ℝ) * 2^⌊r*N t⌋₊) < log (K t) := by
    rw [log_mul (by positivity) (by positivity), log_pow]
    linarith only [mul_le_mul_of_nonneg_right f lg.le, u, he]
  have hK : K t ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,log_zero] at u
    have : 0 < s * (log 2 * N t) := by
      have : 0 < s := lt_of_le_of_lt (not_lt.mp hn) hs
      positivity
    linarith
  have c := (log_lt_log_iff (by positivity) (by positivity)).mp v
  exact_mod_cast c.le

theorem rate_cap (hR : AtLeast N K R) (hN : StrictMono N) (hG : Good .sw L e N K) :
    R ≤ 1 := by
  by_contra! bad
  obtain ⟨t,hk,hw⟩ := ((protect hR hN bad (Nat.succ_pos L)).and hG).exists
  have i := hk.resolve_right (by norm_num)
  rw [one_mul,Nat.floor_natCast] at i
  have h0 := (can_sw_iff ..).mp hw
  have hz : Can .sw L (N t) (K t) 0 := (can_sw_iff ..).mpr
    ⟨h0.1, fun w a => (rankRun_monotone _ w (Nat.zero_le _)).trans (h0.2 w a)⟩
  have := ((can_sw_zero ..).mp hz).2
  rw [Nat.succ_mul] at i
  have z : 0 < 2 ^ N t := by positivity
  omega

theorem prior_bound (hR : AtLeast N K R) (hN : StrictMono N) (hG : Good .sw L e N K)
    (hr : r < R) (hr' : 0 ≤ r) {w : Path} (hw : Legal w) (ht : 0 < time w)
    (hq : 0 ≤ (1 - scores w L / time w)/2) :
    e ≤ (1 - scores w L / time w)/2 * (1-r) := by
  let k := L+1+w.length
  let q := (1 - scores w L / time w)/2
  have hl : L < k := by unfold k;omega
  have lt := hr.trans_le (rate_cap hR hN hG)
  by_contra! bad
  obtain ⟨t,⟨hk,hw'⟩,hg⟩ := (((protect hR hN hr (Nat.zero_lt_of_lt hl)).and hG).and
    (hN.tendsto_atTop.eventually (eventually_mul (sub_pos.mpr bad) (penalty L w+q)))).exists
  let a := ⌊r*N t⌋₊
  have ha : a ≤ N t := by
    have l : r*N t ≤ (N t:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) lt.le
    exact (Nat.floor_mono l).trans (Nat.floor_natCast _).le
  have g : Can .sw L (a+(N t-a)) (K t) ⌊e*N t⌋₊ := by rwa [Nat.add_sub_of_le ha]
  have v' := can_sw_prefix (Nat.zero_lt_of_lt hl) (hk.resolve_right (not_lt.mpr hr')) g
  obtain ⟨d,hd⟩ := distance_exists (n:=N t-a) hl
  have dpos := (distance_iff hd _).mp v'
  have ld : e*N t < d := lt_of_not_ge (fun h => (Nat.not_le.mpr dpos) (Nat.le_floor h))
  have ub := attack hw ht (le_refl k) hd
  rw [Nat.cast_sub ha] at ub
  have t' : r*N t < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have m := mul_le_mul_of_nonneg_left t'.le hq
  unfold q at hg
  linarith only [ub,hg,ld,m]

theorem converse (hl : 1 ≤ L) (hv : Value L v) (hR : AtLeast N K R)
    (hN : StrictMono N) (hG : Good .sw L e N K) (hp : 0 < R) :
    e ≤ (1-v)/2 * (1-R) := by
  have f (r : ℝ) (hr : r < R) (hr' : 0 ≤ r) : e ≤ (1-v)/2 * (1-r) := by
    have t : 0 < 1-r := sub_pos.mpr (hr.trans_le (rate_cap hR hN hG))
    have h : v ≤ 1 - 2*e/(1-r) := by
      apply hv.2
      rintro x ⟨w,hw,ht,rfl⟩
      have q : scores w L / time w ≤ v := hv.1 ⟨w,hw,ht,rfl⟩
      have u := prior_bound hR hN hG hr hr' hw ht (by linarith [half_pos hl hv])
      have g := (div_le_iff₀ t).mpr (show 2*e ≤ (1-scores w L / time w)*(1-r) by linarith)
      linarith
    have u := (div_le_iff₀ t).mp (show 2*e/(1-r) ≤ 1-v by linarith)
    linarith
  have p := half_pos hl hv
  by_contra! bad
  have j := (lt_div_iff₀ p).mpr (show (1-R)*((1-v)/2) < e by linarith)
  obtain ⟨r,h,lt⟩ := exists_between
    (show max 0 (1-e/((1-v)/2)) < R by exact max_lt hp (by linarith))
  obtain ⟨hr1,hr2⟩ := max_lt_iff.mp h
  have u := (lt_div_iff₀ p).mp (show 1-r < e/((1-v)/2) by linarith)
  linarith [f r lt hr1.le]

theorem threshold (hl : 1 ≤ L) (hv : Value L v) : Threshold .sw L ((1-v)/2) := by
  have p := half_pos hl hv
  refine ⟨p,by linarith [value_nonneg hv],?_⟩
  intro e he
  constructor
  · rintro ⟨K,R,hr,hR,hG⟩
    have c := converse hl hv hR strictMono_id hG hr
    linarith [mul_pos p hr]
  · intro h
    have d := sub_pos.mpr h
    have lg : 0 < log 2 := log_pos (by norm_num)
    obtain ⟨R,hR,hr⟩ := exists_between
      (show 0 < 2*((1-v)/2-e)^2 / (((L:ℝ)+1)^2 * log 2) by positivity)
    exact ⟨_,R,hR,rate_of_pow,achievable hv he h hR hr⟩

theorem sparse {K : ℕ → ℕ} (hv : Value L v)
    (hg : Tendsto K atTop atTop)
    (hs : Tendsto (fun n => Real.log (K n : ℝ) / n) atTop (𝓝 0)) :
    ∃ d : ℕ → ℕ, (∀ᶠ n in atTop, Distance L n (K n) (d n)) ∧
      Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 ((1-v)/2)) := by
  have h (n : ℕ) : ∃ d, L < K n → Distance L n (K n) d := by
    by_cases h : L < K n
    · obtain ⟨d,t⟩ := distance_exists (n:=n) h
      exact ⟨d,fun _ => t⟩
    · exact ⟨0,fun hh => False.elim (h hh)⟩
  choose d hd using h
  have ev : ∀ᶠ n in atTop, Distance L n (K n) (d n) :=
    (hg.eventually (eventually_gt_atTop L)).mono (fun n hn => hd n hn)
  refine ⟨d,ev,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro e he
    let x := ((1-v)/2-e)/((L:ℝ)+1)
    have hx : 0 < x := div_pos (sub_pos.mpr he) (by positivity)
    have h' : e < (1-v)/2 - (L+1:ℝ)*x/2 := by
      have : (L+1:ℝ)*x = (1-v)/2-e := mul_div_cancel₀ _ (by positivity)
      linarith
    obtain ⟨m,_,hb⟩ := large hv hx h'
    filter_upwards [ev,hb,hg.eventually (eventually_ge_atTop m),eventually_gt_atTop 0,
      hs.eventually (gt_mem_nhds (show 0 < x^2/2 by positivity))] with n hn hbn hm hp hs'
    have a : (0:ℝ) < n := by positivity
    have t := (div_lt_iff₀ a).mp hs'
    exact (lt_div_iff₀ a).mpr (hbn (K n) hm (by linarith) _ hn)
  · intro e he
    have ex : ∃ w : Path, Legal w ∧ 0 < time w ∧ (1-scores w L/time w)/2 < e := by
      by_contra! bad
      have hu : v ≤ 1-2*e := by
        apply hv.2
        rintro x ⟨w,hw,ht,rfl⟩
        linarith [bad w hw ht]
      linarith
    obtain ⟨w,hw,ht,hlt⟩ := ex
    filter_upwards [ev,hg.eventually (eventually_ge_atTop (L+1+w.length)),
      eventually_mul (sub_pos.mpr hlt) (penalty L w),eventually_gt_atTop 0]
      with n hn hm hz hp
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [attack hw ht hm hn,hz])

end
end P004.Paper.Transfer

namespace P004.Paper
open Transfer

theorem theoremA : A := by
  intro L hl
  obtain ⟨v,hv⟩ := value_exists L
  exact ⟨fun _ _ h => distance_exists h, v,hv,threshold hl hv,
    fun _ _ _ _ _ hr hn hR hg => converse hl hv hR hn hg hr,
    fun _ _ he hep hr hb => achievable hv he hep hr hb,
    fun _ hg hs => sparse hv hg hs⟩

end P004.Paper
