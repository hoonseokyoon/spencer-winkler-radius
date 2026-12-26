/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.Survival
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! P004. Closed specification for the SW paper. The declarations ending in
    Prop are proof targets, not postulates. No result from a general-code
    capacity theorem is an assumption of Main. -/
open Filter Topology
namespace P004.Paper
noncomputable section

/-- Ranks are zero based. The permutation orders all K labels, including
    those already over budget. Its orientation and tie breaking can vary. -/
def Pure {K : ℕ} (n : ℕ) (a : Strategy (Fin K)) : Prop :=
  ∀ w : List Bool, w.length < n →
    ∃ (π : Fin K ≃ Fin K) (b : Bool),
      Monotone (fun i => run a (fun _ => 0) w (π i)) ∧
      ∀ i, a w (π i) = if i.val % 2 = 0 then b else !b

inductive Rule where
  | sw | free
open Rule

def Can (mode : Rule) (L n K E : ℕ) : Prop :=
  0 < K ∧ ∃ a : Strategy (Fin K), (mode = sw → Pure n a) ∧
    Winner L n (E : ℤ) a (fun _ => 0)

/-- A graph rather than a default value for a nonexistent (L+1)st rank. -/
def Distance (L n K d : ℕ) : Prop :=
  L < K ∧ (∃ a : Strategy (Fin K), Pure n a) ∧
    ∀ a : Strategy (Fin K), Pure n a → ∀ E : ℕ,
      (Winner L n (E : ℤ) a (fun _ => 0) ↔ E < d)

def Maximum (mode : Rule) (L n E m : ℕ) : Prop :=
  Can mode L n m E ∧ ∀ K, Can mode L n K E → K ≤ m

def rate (n K : ℕ) : ℝ := Real.log (K : ℝ) / (Real.log 2 * n)

/-- Along lengths N, the lower rate is at least R. No limit at time 0 is used. -/
def AtLeast (N K : ℕ → ℕ) (R : ℝ) : Prop :=
  ∀ r : ℝ, r < R → ∀ᶠ t in atTop, r < rate (N t) (K t)

def Good (mode : Rule) (L : ℕ) (e : ℝ) (N K : ℕ → ℕ) : Prop :=
  ∀ᶠ t in atTop, Can mode L (N t) (K t) ⌊e * N t⌋₊

def Positive (mode : Rule) (L : ℕ) (e : ℝ) : Prop :=
  ∃ (K : ℕ → ℕ) (R : ℝ), 0 < R ∧ AtLeast id K R ∧ Good mode L e id K

def Threshold (mode : Rule) (L : ℕ) (p : ℝ) : Prop :=
  0 < p ∧ p ≤ 1/2 ∧ ∀ e : ℝ, 0 ≤ e → (Positive mode L e ↔ e < p)

/- Real runs. B is true and injects its duration at rank 0. The edge
   between ranks i and i+1 carries flow i+1. All transfers use the old state. -/
abbrev Scores := ℕ → ℝ
abbrev Path := List (Bool × ℝ)

def flow (z : Scores) (b : Bool) (s : ℝ) : ℕ → ℝ
  | 0 => if b then s else 0
  | i+1 => if decide (i % 2 = 1) = b then min s ((z i - z (i+1))/2) else 0

def step (z : Scores) (b : Bool) (s : ℝ) : Scores :=
  fun i => z i + flow z b s i - flow z b s (i+1)

def scores (w : Path) : Scores :=
  w.foldl (fun z a => step z a.1 a.2) (fun _ => 0)

def time (w : Path) : ℝ := (w.map Prod.snd).sum
def Legal (w : Path) : Prop := ∀ a ∈ w, 0 ≤ a.2
def Reduced (w : Path) : Prop :=
  (∀ a ∈ w, 0 < a.2) ∧ w.IsChain (fun x y => x.1 ≠ y.1)

def Value (L : ℕ) (v : ℝ) : Prop :=
  IsLUB {x : ℝ | ∃ w : Path, Legal w ∧ 0 < time w ∧ x = scores w L / time w} v

def Hits (L : ℕ) (v : ℝ) (w : Path) : Prop :=
  Legal w ∧ 0 < time w ∧ scores w L = v * time w

/-- A includes the strict endpoint, every positive lower rate along a
    subsequence, the constructive rate guarantee, and the sparse limit. -/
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

def A : Prop :=
  ∀ L : ℕ, 1 ≤ L →
    (∀ n K : ℕ, L < K → ∃ d, Distance L n K d) ∧
    ∃ v : ℝ, Value L v ∧ Reduction L v

/- A certificate is data, without proof fields. Nonnegative rational rows
   have finite support, with implicit zeros beyond their last entry. -/
abbrev Row := List ℚ
structure Certificate where
  speed : ℚ
  attack : List (Bool × ℚ)
  rows : List Row

def realize (w : List (Bool × ℚ)) : Path := w.map fun a => (a.1, (a.2 : ℝ))
def dot (p : Row) (z : Scores) : ℝ :=
  ∑ i ∈ Finset.range p.length, ((p.getD i 0 : ℚ) : ℝ) * z i

def Certifies (L : ℕ) (c : Certificate) : Prop :=
  0 < c.speed ∧ Hits L c.speed (realize c.attack) ∧
  (List.replicate L (0 : ℚ) ++ [1]) ∈ c.rows ∧
  (∀ p ∈ c.rows, p.sum = 1 ∧ ∀ t ∈ p, 0 ≤ t) ∧
  ∀ w : Path, Legal w → ∀ (b : Bool) (s : ℝ), 0 ≤ s →
    ∀ p ∈ c.rows, ∃ q ∈ c.rows,
      dot p (step (scores w) b s) ≤ dot q (scores w) + c.speed * s

def Short (L : ℕ) (c : Certificate) : Prop :=
  let H := 72 * (64*L)^2 + 2
  c.attack.length ≤ H ∧ c.rows.length ≤ H ∧
  ∀ p ∈ c.rows, p.length ≤ L + 1 + H

/- Self-delimiting binary output. A list starts with a unary length
   (ones terminated by zero). Numerals are little-endian bit lists. -/
def pack {α : Type} (f : α → List Bool) (l : List α) : List Bool :=
  List.replicate l.length true ++ [false] ++ l.flatMap f

def numeral (n : ℕ) : List Bool := pack (fun b => [b]) n.bits
def ratBits (x : ℚ) : List Bool :=
  [decide (x.num < 0)] ++ numeral x.num.natAbs ++ numeral x.den

def bits (c : Certificate) : List Bool :=
  ratBits c.speed ++ pack (fun a => a.1 :: ratBits a.2) c.attack ++
    pack (pack ratBits) c.rows

/- Deterministic one-tape machine. No oracle and no per-L advice.
   Each side of the head is a stack, nearest cell first, then blanks.
   'none' as a symbol is blank and as a transition means halt. -/
abbrev Sym (s : ℕ) := Option (Bool ⊕ Fin s)
def digit {s : ℕ} (b : Bool) : Sym s := some (.inl b)
structure Config (q s : ℕ) where
  state : Fin (q+1)
  left : List (Sym s)
  head : Sym s
  right : List (Sym s)

abbrev TM (q s : ℕ) :=
  Fin (q+1) → Sym s → Option (Fin (q+1) × Sym s × Bool)

def tick {q s : ℕ} (m : TM q s) (u : Config q s) : Config q s :=
  match m u.state u.head with
  | none => u
  | some (v, x, true) => ⟨v, x::u.left, u.right.headD none, u.right.tail⟩
  | some (v, x, false) => ⟨v, u.left.tail, u.left.headD none, x::u.right⟩

def Prints {q s : ℕ} (m : TM q s) (L t : ℕ) (out : List Bool) : Prop :=
  let input : List (Sym s) := List.replicate L (digit true)
  let start : Config q s := ⟨0, [], input.headD none, input.tail⟩
  let stop := (tick m)^[t] start
  let tape := stop.head :: stop.right
  m stop.state stop.head = none ∧ tape.take out.length = out.map digit ∧
    tape.getD out.length none = none

/-- B. One algorithm and one polynomial for all positive list sizes.
    The speed of the output is explicitly the optimum over real paths. -/
def B : Prop :=
  ∃ (q s C d : ℕ) (m : TM q s), 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
    ∃ c : Certificate, Certifies L c ∧ Short L c ∧ Value L c.speed ∧
      Prints m L (C * (L+1)^d) (bits c)

/-- Fixed-message consequence (13), with h the number of runs. -/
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

/- Concrete cases. The lengths are in chronological order, starting with B.
   Uniqueness is asserted only for reduced, positive-time real paths. -/
def alternating : Bool → List ℕ → Path
  | _, [] => []
  | b, n::ns => (b,(n:ℝ)) :: alternating (!b) ns

def Listed (L : ℕ) (v p : ℝ) (ds : List ℕ) : Prop :=
  Value L v ∧ Threshold sw L p ∧ Hits L v (alternating true ds) ∧
    ∃ c : Certificate, Certifies L c ∧ (c.speed : ℝ) = v ∧
      c.rows.length = ds.length ∧ realize c.attack = alternating true ds

def UniqueShape (L : ℕ) (v : ℝ) (ds : List ℕ) : Prop :=
  ∀ w : Path, Reduced w → Hits L v w → ∃ k : ℝ, 0 < k ∧
    w = (alternating true ds).map (fun a => (a.1, k * a.2))

def ten : List ℕ := [256,128,64,64,48,48,40,40,35,28]
def nineteen : List ℕ :=
  [65536,32768,16384,16384,12288,12288,10240,10240,8960,8960,
   8064,8064,7392,7392,6864,6864,6435,5720,4862]

def Cases : Prop :=
  Listed 1 (1/3) (1/3) [2,1] ∧ Listed 2 (1/7) (3/7) [4,2,1] ∧
  Listed 3 (65/751) (343/751) ten ∧
  Listed 4 (15751/255705) (119977/255705) nineteen ∧
  UniqueShape 1 (1/3) [2,1] ∧ UniqueShape 3 (65/751) ten ∧
  {w : Path | Reduced w ∧ time w = 1 ∧ Hits 2 (1/7) w}.Infinite

/- The explicit benchmark is a number. The identification of that
   number with the unrestricted threshold belongs to prior work. -/
def benchmark (L : ℕ) : ℝ := ((2:ℝ)^L-1) / (2^(L+1)-1 : ℝ)
def FreeLaw : Prop := ∀ L : ℕ, 1 ≤ L → Threshold free L (benchmark L)

def Comparison : Prop :=
  (∀ L : ℕ, 1 ≤ L → ∃ p : ℝ, Threshold sw L p ∧
    (p = benchmark L ↔ L ≤ 2) ∧ (3 ≤ L → p < benchmark L) ∧
    (2 ≤ L → 1 / (24 + 64 * ((L/2 : ℕ) : ℝ)) ≤ 1/2 - p ∧
      1/2 - p ≤ 1 / (4*(L:ℝ)+2))) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ L ≥ N,
    ∃ p : ℝ, Threshold sw L p ∧
      a / L ≤ benchmark L - p ∧ benchmark L - p ≤ b / L)

/-- First length of any separation, witnessed at error budget one. -/
def First (L n m k : ℕ) : Prop :=
  (∀ t < n, ∀ E K, Can free L t K E ↔ Can sw L t K E) ∧
  Maximum free L n 1 m ∧ Maximum sw L n 1 k ∧ k < m

def Margin (mode : Rule) (c : ℕ) : Prop :=
  ∀ n K E : ℕ, 1 ≤ n → 9 ≤ K → Can mode 3 n K E → 15*E+c ≤ 7*n

def FiniteResults : Prop :=
  First 1 7 16 12 ∧ First 2 5 10 8 ∧ First 3 4 9 8 ∧
  Margin free 13 ∧ Can free 3 4 9 1 ∧ Margin sw 14 ∧ Can sw 3 2 9 0

def C : Prop := Comparison ∧ FiniteResults

def volume (n E : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (E+1), Nat.choose n i

def fill (E : ℕ) (M : ℕ → ℕ) (n : ℕ) : ℝ :=
  (volume n E : ℝ) * M n / (2:ℝ)^n

/-- D. E is fixed independently of n. Maxima range over all positive
    integers, not just powers of two. -/
def D : Prop :=
  ∀ L E : ℕ, 1 ≤ L → 1 ≤ E →
    ∃ S F : ℕ → ℕ, (∀ n, Maximum sw L n E (S n) ∧ Maximum free L n E (F n)) ∧
      Tendsto (fill E S) atTop (𝓝 ((L:ℝ)-1+1/2^E)) ∧
      Tendsto (fill E F) atTop (𝓝 (L:ℝ)) ∧
      Tendsto (fun n => (S n : ℝ) / F n) atTop (𝓝 (((L:ℝ)-1+1/2^E)/L))

def Main : Prop := A ∧ B ∧ FixedMessages ∧ Cases ∧ C ∧ D

end
end P004.Paper
