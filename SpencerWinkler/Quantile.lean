/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Transfer
public import SpencerWinkler.RankGame

@[expose] public section

/-! Discrete convex duality for a sorted error histogram. The prefix cost
    is the upper envelope of the supporting lines i * e - sum_{a<e} C_a.
    This avoids constructing a new sorting permutation at every step. -/
namespace P004.Paper.Transfer
noncomputable section
abbrev Hist := ℕ → ℕ

def bin (p : Hist) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ e, i ≤ p e then Nat.find h else 0

theorem bin_le {p : Hist} {i e : ℕ} (h : i ≤ p e) : bin p i ≤ e := by
  classical
  rw [bin, dite_eq_left (show ∃ e, i ≤ p e from ⟨e,h⟩)]
  exact Nat.find_min' _ h

theorem bin_spec {p : Hist} {i : ℕ} (h : ∃ e, i ≤ p e) : i ≤ p (bin p i) := by
  classical
  rw [bin, dite_eq_left h]
  exact Nat.find_spec h

theorem bin_iff {p : Hist} (hp : Monotone p) {i e : ℕ} (h : ∃ a, i ≤ p a) :
    bin p i ≤ e ↔ i ≤ p e :=
  ⟨fun h' => (bin_spec h).trans (hp h'), bin_le⟩

def area (p : Hist) (e : ℕ) := ∑ i ∈ Finset.range e, p i
def line (p : Hist) (i e : ℕ) : ℤ := (i:ℤ) * e - area p e
def best (p : Hist) (i : ℕ) := line p i (bin p i)

theorem line_succ (p : Hist) (i e : ℕ) :
    line p i (e+1) = line p i e + i - p e := by
  simp only [line, area, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem line_le {p : Hist} (hp : Monotone p) {i : ℕ} (h : ∃ a, i ≤ p a) (e : ℕ) :
    line p i e ≤ best p i := by
  unfold best
  rcases le_total (bin p i) e with lo|hi
  · induction e,lo using Nat.le_induction with
    | base => exact le_rfl
    | succ e he ih =>
      rw [line_succ]
      have := (bin_iff hp h).mp he
      omega
  · have lt : ∀ d, e+d = bin p i → line p i e ≤ line p i (bin p i) := by
      intro d
      induction d generalizing e with
      | zero => intro h'; simp [← h']
      | succ d ih =>
        intro h'
        have t := ih (e+1) (by omega)
        rw [line_succ] at t
        have : p e < i := lt_of_not_ge (fun he => by have := bin_le he; omega)
        omega
    exact lt (bin p i - e) (by omega)

theorem best_diff {p : Hist} (hp : Monotone p) {i : ℕ} (h : ∃ a, i+1 ≤ p a) :
    best p (i+1) = best p i + bin p (i+1) := by
  obtain ⟨a,ha⟩ := h
  have ex : ∃ a, i ≤ p a := ⟨a, by omega⟩
  have hb := bin_le (show i ≤ p (bin p (i+1)) from
    Nat.le_of_succ_le (bin_spec ⟨a,ha⟩))
  have same : ∀ d, bin p i+d ≤ bin p (i+1) → line p i (bin p i+d) = best p i := by
    intro d
    induction d with
    | zero => simp [best]
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, line_succ, ih (by omega)]
      have hl := (bin_iff hp ex).mp (Nat.le_add_right (bin p i) d)
      have hu := (bin_iff hp (i:=i+1) (e:=bin p i+d) ⟨a,ha⟩).not.mp (by omega)
      omega
  have t := same (bin p (i+1)-bin p i) (by omega)
  rw [Nat.add_sub_of_le hb] at t
  rw [← t, best]
  simp only [line, Nat.cast_add, Nat.cast_one]
  ring

theorem area_step (p : Hist) (b : Bool) (e : ℕ) :
    area (rankStep p b) (e+1) = area p e + halfSide b (p e) := by
  induction e with
  | zero => simp [area, rankStep]
  | succ e ih =>
    unfold area at *
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ p e]
    simp only [rankStep, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have := halfSide_add b (p e)
    omega

theorem step_lower {p : Hist} (hp : Monotone p) {i : ℕ} (h : ∃ a, i ≤ p a)
    (b : Bool) (e : ℕ) :
    line (rankStep p b) i e ≤ best p i + halfSide (!b) i := by
  cases e with
  | zero =>
    have z := line_le hp h 0
    simp [line,area] at z ⊢
    omega
  | succ e =>
    have t := line_le hp h e
    have u := line_le hp h (e+1)
    rw [line_succ] at u
    rw [line, area_step]
    unfold line at t u
    push_cast
    rw [mul_add, mul_one]
    cases b <;> simp [halfSide] <;> omega

theorem step_sandwich {p : Hist} (h : Monotone p) (e : ℕ) (b : Bool) :
    rankStep p b e ≤ p e ∧ p e ≤ rankStep p b (e+1) := by
  have := halfSide_add b (p e)
  have a := halfSide_mono b (h (show e ≤ e+1 by omega))
  have c := halfSide_mono (!b) (h (Nat.sub_le e 1))
  simp only [rankStep, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  split <;> omega

theorem best_step_eq {p : Hist} (hp : Monotone p) {i : ℕ} (hi : p (bin p i) = i)
    (b : Bool) :
    best (rankStep p b) i = best p i + halfSide (!b) i := by
  let e := bin p i
  have h : p e = i := hi
  have he := (step_sandwich hp e b).2
  have lt : i ≤ rankStep p b (e+1) := h.ge.trans he
  refine le_antisymm (step_lower hp ⟨e,h.ge⟩ b _) ?_
  apply le_trans _ (line_le (rankStep_monotone hp b) ⟨_,lt⟩ (e+1))
  change line p i e + _ ≤ _
  rw [line, line, area_step, h]
  push_cast
  rw [mul_add, mul_one]
  have := halfSide_add b i
  omega

theorem tie_gap {p : Hist} (hp : Monotone p) {i : ℕ}
    (h : i < p (bin p i)) (b : Bool) :
    bin (rankStep p b) (i+1) ≤ bin (rankStep p b) i + 1 := by
  have he := (step_sandwich hp (bin p i) b).2
  have u := bin_le (show i+1 ≤ rankStep p b (bin p i+1) from h.trans_le he)
  have v := (step_sandwich hp (bin (rankStep p b) i) b).1
  have t := bin_le ((bin_spec (i:=i) (p:=rankStep p b) ⟨bin p i+1,by omega⟩).trans v)
  omega

def Y (K : ℕ) (w : List Bool) (i : ℕ) : ℝ :=
  (i:ℝ)*w.length - 2*best (rankRun K w) i

variable {K i : ℕ}

theorem occupied (w : List Bool) (h : i ≤ K) : ∃ e, i ≤ rankRun K w e :=
  ⟨w.length, h.trans (rankRun_full K w le_rfl).ge⟩

theorem Ydiff (w : List Bool) (h : i < K) :
    Y K w (i+1) = Y K w i + ((w.length:ℝ) - 2*bin (rankRun K w) (i+1)) := by
  unfold Y
  rw [best_diff (rankRun_monotone K w) (occupied w h)]
  push_cast
  ring

theorem Yraw (w : List Bool) (h : i ≤ K) (b : Bool) :
    Y K w i + δ b i ≤ Y K (w ++ [b]) i ∧
    (rankRun K w (bin (rankRun K w) i) = i → Y K (w ++ [b]) i = Y K w i + δ b i) := by
  have a : δ b i = (i:ℝ) - 2 * halfSide (!b) i := by
    have q : (i:ℤ) - 2 * (halfSide (!b) i:ℤ) =
        if i%2 = 1 then (if b then 1 else -1) else 0 := by
      cases b <;> simp [halfSide] <;> split <;> omega
    have t := congrArg (Int.cast (R:=ℝ)) q
    push_cast at t
    unfold δ
    split at * <;> cases b <;> norm_num at * <;> linarith
  simp only [Y, a, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
    rankRun_append]
  constructor
  · have h' : best (rankStep (rankRun K w) b) i ≤ best (rankRun K w) i + halfSide (!b) i :=
      step_lower (rankRun_monotone K w) (occupied w h) b _
    have hr := Int.cast_le (R:=ℝ) |>.mpr h'
    push_cast at hr
    linarith
  · intro hi
    rw [best_step_eq (rankRun_monotone K w) hi]
    push_cast
    ring

theorem Ynil (K i : ℕ) (h : i ≤ K) : Y K [] i = 0 := by
  have z : bin (rankRun K []) i = 0 := Nat.eq_zero_of_le_zero (bin_le (e:=0) h)
  simp [Y,best,z,line,area]

theorem Yzero (K : ℕ) (w : List Bool) : Y K w 0 = 0 := by
  have z : bin (rankRun K w) 0 = 0 := Nat.eq_zero_of_le_zero (bin_le (e:=0) (Nat.zero_le _))
  simp [Y,best,z,line,area]

theorem Ylocal (w : List Bool) (b : Bool) (k : ℕ) (h : i+1 < K)
    (hi : Inside k (i+1)) {z : Scores} (hz : Sorted k z) :
    LocalStep (Y K w) (total z) (Y K (w ++ [b])) (total (shift k z b 1)) (δ b) (i+1) := by
  have raw := Yraw w h.le b
  let w' := w ++ [b]
  let p := rankRun K w'
  have u := Ydiff w' (show i < K by omega)
  have v := Ydiff w' h
  have t := bin_le (show i+1 ≤ p (bin p (i+2)) from
    Nat.le_of_succ_le (bin_spec (occupied w' h)))
  have tc : (bin p (i+1):ℝ) ≤ bin p (i+2) := by exact_mod_cast t
  refine ⟨obstacle hz b i hi,raw.1,?_,?_⟩
  · change (Y K w' i + Y K w' (i+2))/2 ≤ Y K w' (i+1)
    unfold p at tc
    linarith only [u,v,tc]
  rcases (bin_spec (occupied w h.le)).eq_or_lt with eq|lt
  · exact Or.inl (raw.2 eq.symm).le
  right
  have t' : bin (rankRun K w') (i+2) ≤ bin (rankRun K w') (i+1)+1 := by
    unfold w'
    rw [rankRun_append]
    exact tie_gap (rankRun_monotone K w) lt b
  have tc' : (bin (rankRun K w') (i+2):ℝ) ≤ bin (rankRun K w') (i+1)+1 := by
    exact_mod_cast t'
  change Y K w' (i+1) ≤ (Y K w' i + Y K w' (i+2))/2 + 1
  linarith only [u,v,tc']

def unitPath (w : List Bool) : Path := w.map (fun b => (b,(1:ℝ)))

theorem unit_legal (w : List Bool) : Legal (unitPath w) := by
  rintro a h
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact zero_le_one

theorem unit_time (w : List Bool) : time (unitPath w) = w.length := by
  induction w <;> simp_all [unitPath, time, add_comm]

theorem unit_next (w : List Bool) (b : Bool) (k : ℕ) :
    state k (unitPath (w ++ [b])) = shift k (state k (unitPath w)) b 1 := by
  rw [show unitPath (w ++ [b]) = unitPath w ++ [(b,1)] by simp [unitPath], app]

theorem boundary (h : 0 < K) (w : List Bool) :
    Y K w K = total (state K (unitPath w)) K := by
  induction w using List.reverseRecOn with
  | nil => rw [Ynil _ _ le_rfl]; simp [total,unitPath,state]
  | append_singleton w b ih =>
    have e := le_antisymm (rankRun_le K w _) (bin_spec (occupied (K:=K) w le_rfl))
    rw [(Yraw w le_rfl b).2 e, ih, unit_next, total_shift]
    suffices δ b K = edge K (state K (unitPath w)) b 1 0 - edge K (state K (unitPath w)) b 1 K by
      rw [this]; ring
    cases K with
    | zero => omega
    | succ k =>
      rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with H|H <;>
        cases b <;> norm_num [δ,edge,Nat.add_mod,H]

theorem sandwich {m k : ℕ} (h : m ≤ K) (hm : k = 0 ∨ m ≤ k)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (w : List Bool)
    (bound : ∀ u : List Bool, u.length ≤ w.length →
      lower c m ≤ Y K u m - total (state k (unitPath u)) m ∧
      Y K u m - total (state k (unitPath u)) m ≤ upper m a c m) :
    Sandwiched (Y K w) (total (state k (unitPath w))) m a c := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i hi
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
    rw [Ynil _ _ (hi.trans h)]
    have z : total (state k (unitPath [])) i = 0 := by simp [total,state,unitPath]
    rw [z, sub_zero]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hc,
      mul_nonneg (by positivity) (by linarith)⟩
  | append_singleton w b ih =>
    refine comparison_step (a:=δ b)
      (ih (fun u hu => bound u (by simp;omega))) (by simp [Yzero,total]) (bound _ le_rfl) ?_
    rw [unit_next]
    intro i hi lt
    cases i with
    | zero => omega
    | succ i => exact Ylocal w b k (by omega) (by unfold Inside; omega) (sorted (unit_legal w) k)

theorem finite_sandwich (h : 0 < K) (w : List Bool) :
    Sandwiched (Y K w) (total (state K (unitPath w))) K 0 0 := by
  refine sandwich le_rfl (Or.inr le_rfl) le_rfl le_rfl w ?_
  intro u _
  simp [boundary h,lower,upper]

end
end P004.Paper.Transfer
