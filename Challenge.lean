/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-! # The exact list-decoding radius of the Spencer–Winkler strategy for binary feedback codes
Hoonseok Yoon. Read the seven theorem statements at the end together with the definitions above. -/
@[expose] public section

namespace P004
variable {α : Type*}
/-- A deterministic feedback encoder assigns each label a bit after any received prefix. -/
abbrev Strategy (α : Type*) := List Bool → α → Bool
/-- The continuation encoder after receiving b, with the prefix in chronological order. -/
def after (a : Strategy α) (b : Bool) : Strategy α :=
  fun w => a (b :: w)
/-- Each label whose sent bit disagrees with b incurs one additional error. -/
def move (a : Strategy α) (x : α → ℤ) (b : Bool) (i : α) : ℤ :=
  x i + if a [] i = b then 0 else 1
/-- Mismatch totals after the entire word, starting at the vector x. -/
def run (a : Strategy α) (x : α → ℤ) : List Bool → α → ℤ
  | [] => x
  | b :: w => run (after a b) (move a x b) w
/-- Each received word leaves at most L distinct labels with total at most E. -/
def Winner (L q : ℕ) (E : ℤ) (a : Strategy α) (x : α → ℤ) : Prop :=
  ¬ ∃ w : List Bool, w.length = q ∧
    ∃ W : Finset α, W.card = L+1 ∧ ∀ i ∈ W, run a x w i ≤ E
end P004
open Filter Topology
namespace P004.Paper
noncomputable section
/-- At each history, sort all K labels by errors, breaking ties freely, then alternate bits from either bit. -/
def Pure {K : ℕ} (n : ℕ) (a : Strategy (Fin K)) : Prop :=
  ∀ w : List Bool, w.length < n →
    ∃ (π : Fin K ≃ Fin K) (b : Bool),
      Monotone (fun i => run a (fun _ => 0) w (π i)) ∧
      ∀ i, a w (π i) = if i.val % 2 = 0 then b else !b
/-- Pure Spencer–Winkler (sw) or unrestricted feedback (free). -/
inductive Rule where
  | sw | free
open Rule
/-- K positive labels can be sent in n rounds with list size L against at most E errors. -/
def Can (mode : Rule) (L n K E : ℕ) : Prop :=
  0 < K ∧ ∃ a : Strategy (Fin K), (mode = sw → Pure n a) ∧
    Winner L n (E : ℤ) a (fun _ => 0)
/-- For K greater than L, d is the common first losing error budget of every pure strategy. -/
def Distance (L n K d : ℕ) : Prop :=
  L < K ∧ (∃ a : Strategy (Fin K), Pure n a) ∧
    ∀ a : Strategy (Fin K), Pure n a → ∀ E : ℕ,
      (Winner L n (E : ℤ) a (fun _ => 0) ↔ E < d)
/-- Largest feasible message count, allowing every positive integer. -/
def Maximum (mode : Rule) (L n E m : ℕ) : Prop :=
  Can mode L n m E ∧ ∀ K, Can mode L n K E → K ≤ m
/-- Binary logarithm of K divided by n. -/
def rate (n K : ℕ) : ℝ := Real.log (K : ℝ) / (Real.log 2 * n)
/-- The lower asymptotic rate along lengths N is at least R. -/
def AtLeast (N K : ℕ → ℕ) (R : ℝ) : Prop :=
  ∀ r : ℝ, r < R → ∀ᶠ t in atTop, r < rate (N t) (K t)
/-- Eventual feasibility at budgets given by rounding e times the block length down. -/
def Good (mode : Rule) (L : ℕ) (e : ℝ) (N K : ℕ → ℕ) : Prop :=
  ∀ᶠ t in atTop, Can mode L (N t) (K t) ⌊e * N t⌋₊
/-- Some strictly positive lower rate is achievable along all sufficiently large lengths. -/
def Positive (mode : Rule) (L : ℕ) (e : ℝ) : Prop :=
  ∃ (K : ℕ → ℕ) (R : ℝ), 0 < R ∧ AtLeast id K R ∧ Good mode L e id K
/-- Positive rates for nonnegative error fractions exactly below p. The endpoint is excluded. -/
def Threshold (mode : Rule) (L : ℕ) (p : ℝ) : Prop :=
  0 < p ∧ p ≤ 1/2 ∧ ∀ e : ℝ, 0 ≤ e → (Positive mode L e ↔ e < p)

/-- Real scores indexed by ranks starting at zero. -/
abbrev Scores := ℕ → ℝ
/-- Finite chronological sequence of response bits and real run durations. -/
abbrev Path := List (Bool × ℝ)
/-- Inflow at rank zero is s on true. Active edges i+1 move at most s and at most half the gap. -/
def flow (z : Scores) (b : Bool) (s : ℝ) : ℕ → ℝ
  | 0 => if b then s else 0
  | i+1 => if decide (i % 2 = 1) = b then min s ((z i - z (i+1))/2) else 0
/-- Update all ranks simultaneously, using inflow less outflow. -/
def step (z : Scores) (b : Bool) (s : ℝ) : Scores :=
  fun i => z i + flow z b s i - flow z b s (i+1)
/-- Apply all runs from zero scores. -/
def scores (w : Path) : Scores :=
  w.foldl (fun z a => step z a.1 a.2) (fun _ => 0)
/-- Sum of run durations. -/
def time (w : Path) : ℝ := (w.map Prod.snd).sum
/-- All durations are nonnegative. -/
def Legal (w : Path) : Prop := ∀ a ∈ w, 0 ≤ a.2
/-- Durations are positive and consecutive response bits alternate. -/
def Reduced (w : Path) : Prop :=
  (∀ a ∈ w, 0 < a.2) ∧ w.IsChain (fun x y => x.1 ≠ y.1)
/-- Supremum of rank L score per unit time over legal paths of positive duration. -/
def Value (L : ℕ) (v : ℝ) : Prop :=
  IsLUB {x : ℝ | ∃ w : Path, Legal w ∧ 0 < time w ∧ x = scores w L / time w} v
/-- The legal path realizes speed v at rank L in positive total time. -/
def Hits (L : ℕ) (v : ℝ) (w : Path) : Prop :=
  Legal w ∧ 0 < time w ∧ scores w L = v * time w
/-- Threshold, rate bounds (including the subsequence converse), and a sparse-message limit. -/
def Reduction (L : ℕ) (v : ℝ) : Prop :=
  let p := (1-v)/2
  Threshold sw L p ∧
  (∀ (e R : ℝ) (N K : ℕ → ℕ), 0 ≤ e → 0 < R → StrictMono N →
    AtLeast N K R → Good sw L e N K → e ≤ p*(1-R)) ∧
  (∀ e R : ℝ, 0 ≤ e → e < p → 0 < R →
    R < 2*(p-e)^2 / (((L:ℝ)+1)^2 * Real.log 2) →
    Good sw L e id (fun n => 2 ^ ⌊R * n⌋₊)) ∧
  (∀ K : ℕ → ℕ, Tendsto K atTop atTop →
    Tendsto (fun n => Real.log (K n : ℝ) / n) atTop (𝓝 0) →
    ∃ d : ℕ → ℕ, (∀ᶠ n in atTop, Distance L n (K n) (d n)) ∧
      Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 p))
/-- Exact finite distance exists and the optimal real speed determines the pure threshold. -/
def A : Prop :=
  ∀ L : ℕ, 1 ≤ L →
    (∀ n K : ℕ, L < K → ∃ d, Distance L n K d) ∧
    ∃ v : ℝ, Value L v ∧ Reduction L v

/-- Finitely supported sequence of rationals, extended on the right by zeros. -/
abbrev Row := List ℚ
/-- The claimed speed, a rational attaining path and the rows of a potential. -/
structure Certificate where
  speed : ℚ
  attack : List (Bool × ℚ)
  rows : List Row
/-- Cast the rational attack durations to reals. -/
def realize (w : List (Bool × ℚ)) : Path := w.map fun a => (a.1, (a.2 : ℝ))
/-- Pairing of a row with the real scores. -/
def dot (p : Row) (z : Scores) : ℝ :=
  ∑ i ∈ Finset.range p.length, ((p.getD i 0 : ℚ) : ℝ) * z i
/-- An attaining path and probability rows that contain the target and bound each real step. -/
def Certifies (L : ℕ) (c : Certificate) : Prop :=
  0 < c.speed ∧ Hits L c.speed (realize c.attack) ∧
  (List.replicate L (0 : ℚ) ++ [1]) ∈ c.rows ∧
  (∀ p ∈ c.rows, p.sum = 1 ∧ ∀ t ∈ p, 0 ≤ t) ∧
  ∀ w : Path, Legal w → ∀ (b : Bool) (s : ℝ), 0 ≤ s →
    ∀ p ∈ c.rows, ∃ q ∈ c.rows,
      dot p (step (scores w) b s) ≤ dot q (scores w) + c.speed * s
/-- Explicit bounds on path length, row count and row width. -/
def Short (L : ℕ) (c : Certificate) : Prop :=
  let H := 72 * (64*L)^2 + 2
  c.attack.length ≤ H ∧ c.rows.length ≤ H ∧
  ∀ p ∈ c.rows, p.length ≤ L + 1 + H

/-- Encode a list by a unary length terminated by zero, followed by the encoded entries. -/
def pack {α : Type} (f : α → List Bool) (l : List α) : List Bool :=
  List.replicate l.length true ++ [false] ++ l.flatMap f
/-- Encode the little-endian bits of a natural number using pack. -/
def numeral (n : ℕ) : List Bool := pack (fun b => [b]) n.bits
/-- Sign bit, magnitude of the numerator, and positive denominator of a reduced rational. -/
def ratBits (x : ℚ) : List Bool :=
  [decide (x.num < 0)] ++ numeral x.num.natAbs ++ numeral x.den
/-- Serialize speed, chronological attack and rows, in that order. -/
def bits (c : Certificate) : List Bool :=
  ratBits c.speed ++ pack (fun a => a.1 :: ratBits a.2) c.attack ++
    pack (pack ratBits) c.rows

/-- Blank, a binary digit, or one of s work symbols. -/
abbrev Sym (s : ℕ) := Option (Bool ⊕ Fin s)
/-- Tape symbol storing a bit. -/
def digit {s : ℕ} (b : Bool) : Sym s := some (.inl b)
/-- State, left stack, current cell and right stack. Beyond each stack the tape is blank. -/
structure Config (q s : ℕ) where
  state : Fin (q+1)
  left : List (Sym s)
  head : Sym s
  right : List (Sym s)
/-- Deterministic one-tape machine. A transition halts or writes, changes state and moves one cell. -/
abbrev TM (q s : ℕ) :=
  Fin (q+1) → Sym s → Option (Fin (q+1) × Sym s × Bool)
/-- Halted configurations stay fixed. A true direction moves the head right. -/
def tick {q s : ℕ} (m : TM q s) (u : Config q s) : Config q s :=
  match m u.state u.head with
  | none => u
  | some (v, x, true) => ⟨v, x::u.left, u.right.headD none, u.right.tail⟩
  | some (v, x, false) => ⟨v, u.left.tail, u.left.headD none, x::u.right⟩
/-- Start on L ones in state zero. Halt by time t with the output under the head followed by a blank. -/
def Prints {q s : ℕ} (m : TM q s) (L t : ℕ) (out : List Bool) : Prop :=
  let input : List (Sym s) := List.replicate L (digit true)
  let start : Config q s := ⟨0, [], input.headD none, input.tail⟩
  let stop := (tick m)^[t] start
  let tape := stop.head :: stop.right
  m stop.state stop.head = none ∧ tape.take out.length = out.map digit ∧
    tape.getD out.length none = none
/-- One machine and one polynomial in unary L suffice to print an exact certificate. -/
def B : Prop :=
  ∃ (q s C d : ℕ) (m : TM q s), 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ c : Certificate, Certifies L c ∧ Short L c ∧ Value L c.speed ∧
      Prints m L (C * (L+1)^d) (bits c)
/-- Finite distance bounds from any attaining path and an all-length obstruction at the threshold. -/
def FixedMessages : Prop :=
  ∀ (L : ℕ) (v : ℝ) (w : Path), 1 ≤ L → Value L v → Hits L v w →
    let j := L + 1
    let h := w.length
    let p := (1-v)/2
    let C := ((h : ℝ) + (j-1 : ℕ) * ((h : ℝ)+1))/2
    (∀ n K : ℕ, j+h ≤ K → ∃ d : ℕ, Distance L n K d ∧
      p*n - (j:ℝ)*((K:ℝ)-j)/2 ≤ d ∧ (d:ℝ) ≤ p*n + C) ∧
    (∀ n K : ℕ, j+h ≤ K → (j+h)*2^⌈C/p⌉₊ ≤ K →
      ¬ Can sw L n K ⌊p*n⌋₊)

/-- Start with the specified bit, taking the given run lengths in order and switching after each run. -/
def alternating : Bool → List ℕ → Path
  | _, [] => []
  | b, n::ns => (b,(n:ℝ)) :: alternating (!b) ns
/-- Optimal speed, threshold, attaining durations starting on true, and a certificate with one row per run. -/
def Listed (L : ℕ) (v p : ℝ) (ds : List ℕ) : Prop :=
  Value L v ∧ Threshold sw L p ∧ Hits L v (alternating true ds) ∧
    ∃ c : Certificate, Certifies L c ∧ (c.speed : ℝ) = v ∧
      c.rows.length = ds.length ∧ realize c.attack = alternating true ds
/-- Every reduced optimizer has exactly these alternating durations up to a common positive factor. -/
def UniqueShape (L : ℕ) (v : ℝ) (ds : List ℕ) : Prop :=
  ∀ w : Path, Reduced w → Hits L v w → ∃ k : ℝ, 0 < k ∧
    w = (alternating true ds).map (fun a => (a.1, k * a.2))
/-- The ten run lengths for list size three. -/
def ten : List ℕ := [256,128,64,64,48,48,40,40,35,28]
/-- The nineteen run lengths for list size four. -/
def nineteen : List ℕ :=
  [65536,32768,16384,16384,12288,12288,10240,10240,8960,8960,
   8064,8064,7392,7392,6864,6864,6435,5720,4862]
/-- Exact small-list examples, uniqueness for one and three, and infinitely many shapes for two. -/
def Cases : Prop :=
  Listed 1 (1/3) (1/3) [2,1] ∧ Listed 2 (1/7) (3/7) [4,2,1] ∧
  Listed 3 (65/751) (343/751) ten ∧
  Listed 4 (15751/255705) (119977/255705) nineteen ∧
  UniqueShape 1 (1/3) [2,1] ∧ UniqueShape 3 (65/751) ten ∧
  {w : Path | Reduced w ∧ time w = 1 ∧ Hits 2 (1/7) w}.Infinite

/-- The explicit number used for comparison in C. -/
def benchmark (L : ℕ) : ℝ := ((2:ℝ)^L-1) / (2^(L+1)-1 : ℝ)
/-- Context only. The unrestricted threshold law is neither assumed nor proved by Main. -/
def FreeLaw : Prop := ∀ L : ℕ, 1 ≤ L → Threshold free L (benchmark L)
/-- Equality with the benchmark exactly for one and two. The eventual gap has order one over L. -/
def Comparison : Prop :=
  (∀ L : ℕ, 1 ≤ L → ∃ p : ℝ, Threshold sw L p ∧
    (p = benchmark L ↔ L ≤ 2) ∧ (3 ≤ L → p < benchmark L) ∧
    (2 ≤ L → 1 / (24 + 64 * ((L/2 : ℕ) : ℝ)) ≤ 1/2 - p ∧
      1/2 - p ≤ 1 / (4*(L:ℝ)+2))) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ L ≥ N,
    ∃ p : ℝ, Threshold sw L p ∧
      a / L ≤ benchmark L - p ∧ benchmark L - p ≤ b / L)
/-- Earliest block length with any separation, witnessed by unequal maxima at one error. -/
def First (L n m k : ℕ) : Prop :=
  (∀ t < n, ∀ E K, Can free L t K E ↔ Can sw L t K E) ∧
  Maximum free L n 1 m ∧ Maximum sw L n 1 k ∧ k < m
/-- With list size three and at least nine messages, the additive margin is at least c. -/
def Margin (mode : Rule) (c : ℕ) : Prop :=
  ∀ n K E : ℕ, 1 ≤ n → 9 ≤ K → Can mode 3 n K E → 15*E+c ≤ 7*n
/-- First separations and sharp margins, each accompanied by attainment. -/
def FiniteResults : Prop :=
  First 1 7 16 12 ∧ First 2 5 10 8 ∧ First 3 4 9 8 ∧
  Margin free 13 ∧ Can free 3 4 9 1 ∧ Margin sw 14 ∧ Can sw 3 2 9 0
/-- The asymptotic and finite comparisons. -/
def C : Prop := Comparison ∧ FiniteResults

/-- Cardinality of a binary Hamming ball of radius E in length n. -/
def volume (n E : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (E+1), Nat.choose n i
/-- Message count times ball volume divided by the number of received words. -/
def fill (E : ℕ) (M : ℕ → ℕ) (n : ℕ) : ℝ :=
  (volume n E : ℝ) * M n / (2:ℝ)^n
/-- Fixed positive list size and error budget. Maximal counts, volume limits, and their limiting ratio. -/
def D : Prop :=
  ∀ L E : ℕ, 1 ≤ L → 1 ≤ E →
    ∃ S F : ℕ → ℕ, (∀ n, Maximum sw L n E (S n) ∧ Maximum free L n E (F n)) ∧
      Tendsto (fill E S) atTop (𝓝 ((L:ℝ)-1+1/2^E)) ∧
      Tendsto (fill E F) atTop (𝓝 (L:ℝ)) ∧
      Tendsto (fun n => (S n : ℝ) / F n) atTop (𝓝 (((L:ℝ)-1+1/2^E)/L))
/-- The conjunction of the four theorems, the fixed-message bound, and the small-list results. -/
def Main : Prop := A ∧ B ∧ FixedMessages ∧ Cases ∧ C ∧ D
end
end P004.Paper

open P004.Paper
namespace SpencerWinkler
/-- At each prefix, rank all messages by mismatches and send alternating bits. For fixed list size L ≥ 1 the positive-rate threshold is p = (1−v)/2, where v is the optimal score per unit time at rank L+1. The endpoint itself is impossible at positive rate. -/
theorem reduction : A := by sorry
/-- Given L in unary, one deterministic single-tape machine prints v, a path reaching it and rational rows that bound every legal path. The answers are exact and the time is polynomial in L. -/
theorem synthesis : B := by sorry
/-- Any optimal path of h runs yields two-sided distance bounds for K ≥ L+1+h. Once the fixed number K of messages is sufficiently large, the strategy fails at budget ⌊pn⌋ for every length n. -/
theorem fixedMessages : FixedMessages := by sorry
/-- The thresholds for L = 1, 2, 3, 4 are 1/3, 3/7, 343/751 and 119977/255705. Among reduced paths, the optimizer is unique up to scale for L = 1, 3. Infinitely many shapes are optimal for L = 2. -/
theorem smallLists : Cases := by sorry
/-- The loss from (2^L−1)/(2^(L+1)−1) is zero for L = 1, 2, strictly positive thereafter and of order 1/L. For L = 3, K ≥ 9 and n ≥ 1, the least feasible 7n−15E is 13 without restriction and 14 under alternation. -/
theorem comparison : C := by sorry
/-- Fix integers L,E ≥ 1. Multiply the maximal message counts by the fraction of words in a binary ball of radius E. The limits are L−1+2^(−E) for alternation and L without restriction. Their ratio tends to (L−1+2^(−E))/L. -/
theorem fixedErrors : D := by sorry
/-- All six conclusions hold together. The numerical comparison does not assume the separate theorem identifying the unrestricted positive-rate threshold. -/
theorem main : Main := by sorry
end SpencerWinkler
