/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.FluidSlope
public import SpencerWinkler.Consequences

@[expose] public section

/-! Integer weights of common denominator D.  Proofs compare each row to
itself or its immediate successor.  The head is treated separately on B. -/
namespace P004.Paper.Fluid
noncomputable section

abbrev Weights := List ℤ

def normRow (D : ℤ) (p : Weights) : Row := p.map (fun a : ℤ => (a:ℚ) / D)

def prod (z : Scores) : ℕ → Weights → ℝ
  | _, [] => 0
  | i, x::p => x*z i + prod z (i+1) p

theorem norm_dot (D : ℤ) (p : Weights) (z : Scores) :
    dot (normRow D p) z = prod z 0 p / D := by
  have aux (i : ℕ) (q : Weights) :
      (∑ j ∈ Finset.range (normRow D q).length,
        ((List.getD (normRow D q) j 0 : ℚ):ℝ) * z (i+j)) = prod z i q / D := by
    induction q generalizing i with
    | nil => simp [prod, normRow]
    | cons x q ih =>
      have eq : normRow D (x::q) = (x:ℚ) / D :: normRow D q := rfl
      rw [eq, List.length_cons, Finset.sum_range_succ', prod]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, Rat.cast_div,
        Rat.cast_intCast]
      rw [add_div, add_comm, div_mul_eq_mul_div]
      congr 1
      rw [← ih (i+1)]
      apply Finset.sum_congr rfl
      intro j _
      rw [show i+(j+1) = i+1+j by omega]
  simpa only [dot, Nat.zero_add] using aux 0 p

def valid (D : ℤ) (p : Weights) : Bool :=
  decide (p.sum = D) && p.all (fun x => decide (0 ≤ x))

theorem valid_norm {D : ℤ} (hD : 0 < D) {p : Weights} (h : valid D p) :
    (normRow D p).sum = 1 ∧ ∀ t ∈ normRow D p, 0 ≤ t := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  constructor
  · have aux (q : Weights) : (normRow D q).sum = (q.sum:ℚ) / D := by
      induction q with
      | nil => simp [normRow]
      | cons x q ih =>
        have eq : normRow D (x::q) = (x:ℚ) / D :: normRow D q := rfl
        rw [eq, List.sum_cons, List.sum_cons, Int.cast_add, add_div, ih]
    rw [aux, h.1, div_self hd.ne']
  rintro _ ht
  unfold normRow at ht
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ p, (x:ℚ) / D = _ := List.mem_map.mp ht
  exact div_nonneg (by exact_mod_cast h.2 x hx) hd.le

def hd (p : Weights) := p.headD 0
def tl (p : Weights) := p.tail
def rest (p : Weights) := tl (tl p)
def delta (p : Weights) := hd (tl p) - hd p

def diffs : ℕ → Weights → List ℤ
  | 0, _ => []
  | n+1,p => delta p :: diffs n (rest p)

/-- Check that the two masses in each pair are preserved, including
the implicit zeros just past the last nonzero entry. -/
def balanced : ℕ → Weights → Weights → Bool
  | 0,p,q => p.isEmpty && q.isEmpty
  | n+1,p,q => decide (hd p + hd (tl p) = hd q + hd (tl q)) && balanced n (rest p) (rest q)

def shifts : ℕ → Weights → Weights → List ℤ
  | 0,_,_ => []
  | n+1,p,q => 2*(hd q - hd p) :: shifts n (rest p) (rest q)

theorem split_prod (z : Scores) (i : ℕ) (p : Weights) :
    prod z i p = hd p * z i + prod z (i+1) (tl p) := by
  cases p
  · simp [hd, tl, prod]
  rfl

theorem sum_shifts {p q : Weights} {n : ℕ} (h : balanced n p q) (z : Scores) (i : ℕ) :
    prod z i q - prod z i p = weighted z i (shifts n p q) := by
  induction n generalizing p q i with
  | zero =>
    simp [balanced] at h
    rw [h.1, h.2]; simp [prod, weighted, shifts]
  | succ n ih =>
    simp only [balanced, Bool.and_eq_true, decide_eq_true_eq] at h
    have hsum : (hd p:ℝ) + hd (tl p) = (hd q:ℝ) + hd (tl q) := by exact_mod_cast h.1
    rw [split_prod z i q, split_prod z i p, split_prod z (i+1) (tl q),
      split_prod z (i+1) (tl p), shifts, weighted, ← ih h.2]
    simp only [gap, rest, Int.cast_mul, Int.cast_ofNat, Int.cast_sub]
    linarith only [congrArg (fun v => v*z (i+1)) hsum]

def offset (b : Bool) := if b then 1 else 0
def skip (b : Bool) (p : Weights) := if b then tl p else p
def root (b : Bool) (p : Weights) : ℤ := if b then hd p else 0

theorem flow_pair {z : Scores} {s : ℝ} {b : Bool} {i : ℕ}
    (hi : decide (i % 2 = 1) = b) (hz : flow z b s i = 0) :
    step z b s i = z i - min s (gap z i) ∧
    step z b s (i+1) = z (i+1) + min s (gap z i) ∧ flow z b s (i+2) = 0 := by
  have hz' : flow z b s (i+2) = 0 := by
    have : decide ((i+1)%2 = 1) ≠ b := by
      rw [← hi]; simp; omega
    simp [flow, this]
  have hv : flow z b s (i+1) = min s (gap z i) := by simp [flow, hi, gap]
  simp only [step, hz, hz', hv, add_zero, sub_zero, and_self]

theorem sum_moves {p q : Weights} {n : ℕ} {z : Scores} {s : ℝ} {b : Bool} {i : ℕ}
    (h : balanced n p q) (hi : decide (i % 2 = 1) = b) (hz : flow z b s i = 0) :
    prod (step z b s) i p - prod z i p = moveSum z s i (diffs n p) := by
  induction n generalizing p q i with
  | zero =>
    simp [balanced] at h
    rw [h.1]; simp [prod, moveSum, diffs]
  | succ n ih =>
    simp only [balanced, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := flow_pair hi hz
    have h2i : decide ((i+2) % 2 = 1) = b := by rw [show (i+2)%2=i%2 by omega, hi]
    rw [split_prod _ i p, split_prod z i p, split_prod _ (i+1) (tl p),
      split_prod z (i+1) (tl p), diffs, moveSum, ← ih h.2 h2i h3, h1, h2]
    simp only [rest, delta, Int.cast_sub]
    ring

def massOK (n : ℕ) (b : Bool) (p q : Weights) : Bool :=
  decide (root b p = root b q) && balanced n (skip b p) (skip b q)

theorem difference {n : ℕ} {p q : Weights} {b : Bool} (h : massOK n b p q) (z : Scores) :
    prod z 0 q - prod z 0 p =
    weighted z (offset b) (shifts n (skip b p) (skip b q)) := by
  simp only [massOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← sum_shifts h.2]
  cases b
  · rfl
  have heq : hd p = hd q := h.1
  rw [split_prod z 0 q, split_prod z 0 p, heq, add_sub_add_left_eq_sub]
  rfl

theorem increment {n : ℕ} {p q : Weights} {b : Bool} (h : massOK n b p q)
    (z : Scores) (s : ℝ) (c : ℤ) :
    prod (step z b s) 0 p - c*s - prod z 0 p =
    gain z s (offset b) (root b p-c) (diffs n (skip b p)) := by
  have hi : decide (offset b % 2 = 1) = b := by cases b <;> rfl
  have hz : flow z b s (offset b) = 0 := by cases b <;> rfl
  have ht := sum_moves (Bool.and_eq_true_iff.mp h).2 hi hz
  rw [gain, ← ht, Int.cast_sub]
  cases b
  · simp only [offset, skip, root, Bool.false_eq_true, ite_false, Int.cast_zero]; ring
  have h0 : step z true s 0 = z 0 + s := by simp [step, flow]
  rw [split_prod _ 0 p, split_prod z 0 p, h0]
  simp only [offset, skip, root, ite_true]
  ring



/-- Each active link uses a pivot k. The checker expects the slopes before
that pivot to be strictly negative and the positive block to have no ties. -/
def link (n : ℕ) (c : ℤ) (b : Bool) (p q : Weights) (k : ℕ) : Bool :=
  let x := root b p - c
  let ds := diffs n (skip b p)
  massOK n b p q && peak k x ds &&
    decide (shifts n (skip b p) (skip b q) = transfer k x ds)

/-- A run of the other letter has no positive slope. -/
def idle (n : ℕ) (c : ℤ) (b : Bool) (p : Weights) : Bool :=
  massOK n b p p && down false (root b p-c) (diffs n (skip b p))

variable {n k : ℕ} {c : ℤ} {b : Bool} {p q : Weights} {z : Scores} {s : ℝ}

theorem link_bound (o : Ordered z) (hs : 0 < s) (h : link n c b p q k)
    (good : prod z 0 p ≤ prod (step z b s) 0 p - c*s) :
    prod (step z b s) 0 p - c*s ≤ prod z 0 q ∧
    (prod (step z b s) 0 p - c*s = prod z 0 q → s = gap z (offset b + 2*k)) := by
  simp only [link, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := increment h.1.1 z s c
  have ht := difference h.1.1 z
  rw [h.2] at ht
  obtain ⟨hh, hs'⟩ := peak_sound o hs h.1.2 ((sub_nonneg.mpr good).trans he.le)
  refine ⟨by linarith, fun heq => hs' ?_⟩
  rw [← he, ← ht, heq]

theorem idle_bound (o : Ordered z) (hs : 0 ≤ s) (h : idle n c b p) :
    prod (step z b s) 0 p - c*s ≤ prod z 0 p := by
  simp only [idle, Bool.and_eq_true] at h
  rw [← sub_nonpos, increment h.1]
  exact (down_sound o hs h.2).1

theorem zero_step (o : Ordered z) : step z b 0 = z := by
  have h (i : ℕ) : flow z b 0 i = 0 := by
    cases i with
    | zero => simp [flow]
    | succ i => simp [flow, ← gap.eq_def, min_eq_left (o i).1]
  ext i
  simp [step, h]

def pairOK (n : ℕ) (c : ℤ) (p q : Weights) (k : ℕ) : Bool :=
  (idle n c false p || link n c false p q k) &&
  (idle n c true p || link n c true p q k)

theorem pair_bound (o : Ordered z) (hs : 0 ≤ s) (h : pairOK n c p q k) (b : Bool) :
    prod (step z b s) 0 p - c*s ≤ prod z 0 p ∨
    prod (step z b s) 0 p - c*s ≤ prod z 0 q := by
  rcases hs.eq_or_lt with rfl | hp
  · left; rw [zero_step o, mul_zero, sub_zero]
  have hb : idle n c b p ∨ link n c b p q k := by
    simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true] at h
    cases b
    · exact h.1
    exact h.2
  rcases hb with h₁ | h₁
  · exact Or.inl (idle_bound o hs h₁)
  rcases le_total (prod (step z b s) 0 p - c*s) (prod z 0 p) with le | le
  · exact Or.inl le
  exact Or.inr (link_bound o hp h₁ le).1

abbrev Family := List (Weights × ℕ)
def weights (xs : Family) := xs.map Prod.fst

def checked (n : ℕ) (D c : ℤ) : Family → Bool
  | [] => true
  | (p,k)::xs => valid D p && pairOK n c p (xs.headD (p,k)).1 k && checked n D c xs

def Covered (c : ℤ) (ps : List Weights) : Prop :=
  ∀ p ∈ ps, ∀ z, Ordered z → ∀ b s, 0 ≤ s →
    ∃ q ∈ ps, prod (step z b s) 0 p - c*s ≤ prod z 0 q

theorem checked_sound {D : ℤ} {xs : Family} (h : checked n D c xs) :
    (∀ p ∈ weights xs, valid D p) ∧ Covered c (weights xs) := by
  induction xs with
  | nil => simp [Covered, weights]
  | cons a xs ih =>
    obtain ⟨p,k⟩ := a
    simp only [checked, Bool.and_eq_true] at h
    obtain ⟨valids, stepper⟩ := ih h.2
    have wt : weights ((p,k)::xs) = p :: weights xs := rfl
    rw [wt]
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1.1
      exact valids _ hy
    intro y hy z o b s hs
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases pair_bound o hs h.1.2 b with lp | lq
      · exact ⟨_, List.mem_cons_self, lp⟩
      refine ⟨_, ?_, lq⟩
      cases xs <;> simp [weights]
    obtain ⟨q, hq, le⟩ := stepper y hy z o b s hs
    exact ⟨q, List.mem_cons_of_mem _ hq, le⟩

def table (D : ℤ) (xs : Family) := (weights xs).map (normRow D)

theorem checked_rows {D : ℤ} (hD : 0 < D) {xs : Family} (h : checked n D c xs)
    (v : ℚ) (hv : v = (c:ℚ)/D) :
    (∀ p ∈ table D xs, p.sum = 1 ∧ ∀ t ∈ p, 0 ≤ t) ∧
    ∀ w : Path, Legal w → ∀ b s, 0 ≤ s →
      ∀ p ∈ table D xs, ∃ q ∈ table D xs,
        dot p (step (scores w) b s) ≤ dot q (scores w) + v * s := by
  obtain ⟨val, cover⟩ := checked_sound h
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact valid_norm hD (val _ hq)
  intro w hw b s hs p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨r,hr,le⟩ := cover _ hq _ (ordered hw) b s hs
  refine ⟨normRow D r, List.mem_map_of_mem hr, ?_⟩
  rw [norm_dot, norm_dot, hv, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
    div_mul_eq_mul_div, ← add_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mp le) (by exact_mod_cast hD.le)

end
end P004.Paper.Fluid
