/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.BitAdd
public import SpencerWinkler.PolyData

@[expose] public section

/-! Restoring division, Euclid, and unary arithmetic. Two Euclidean
updates at once halve the second argument even on the last iteration. -/
namespace P004.Paper.Poly
variable {I : Type} {n : I → ℕ} {x : I → W} {a b : I → ℕ}

namespace Binary

def quotientBit (b r : ℕ) : Bool := if b = 0 then false else decide (b ≤ r)

theorem quotient_step (d : Bool) (u b : ℕ) :
    Nat.bit d u / b = Nat.bit (quotientBit b (Nat.bit d (u%b))) (u/b) ∧
    Nat.bit d u % b = if quotientBit b (Nat.bit d (u%b)) then Nat.bit d (u%b)-b
      else Nat.bit d (u%b) := by
  by_cases h : b = 0
  · simp [h,quotientBit]
  have hp : 0 < b := Nat.pos_of_ne_zero h
  let r := Nat.bit d (u%b)
  have hsmall : r < 2*b := by
    have hmod := Nat.mod_lt u hp
    unfold r
    cases d <;> simp <;> omega
  have shift : Nat.bit d u = 2*(u/b)*b + r := by
    unfold r
    rw [Nat.bit_val,Nat.bit_val]
    linarith only [Nat.div_add_mod u b]
  by_cases take : b ≤ r
  · have hy : quotientBit b (Nat.bit d (u%b)) = true := by
      rw [quotientBit,ite_eq_right h]; exact decide_eq_true take
    rw [hy, Nat.bit_true, ite_eq_left rfl]
    have q : Nat.bit d u / b = 2*(u/b)+1 :=
      Nat.div_eq_of_lt_le (by linarith only [shift,take]) (by linarith only [shift,hsmall])
    refine ⟨q, ?_⟩
    rw [Nat.mod_eq_sub_div_mul,q,shift,add_mul,one_mul]
    change _ = r-b
    omega
  have hy : quotientBit b (Nat.bit d (u%b)) = false := by
    rw [quotientBit,ite_eq_right h]; exact decide_eq_false take
  rw [hy,Nat.bit_false]
  have q : Nat.bit d u / b = 2*(u/b) :=
    Nat.div_eq_of_lt_le (by linarith only [shift]) (by linarith only [shift,lt_of_not_ge take])
  refine ⟨q,?_⟩
  rw [Nat.mod_eq_sub_div_mul,q,shift,Nat.add_sub_cancel_left]
  rfl

end Binary

theorem BN.divmod (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    P n x (fun i => packWord (a i / b i).bits (a i % b i).bits) := by
  let F (i : I) (u _ : ℕ) := packWord (u / b i).bits (u % b i).bits
  refine Binary.bitFold ha (BN.const 0) hx F
    ((P.const (packWord [] [])).congr (by simp [F]))
    (limit:=fun i => 3*(a i).size+1)
    (((Bound.const 3).mul (ha.size_bound hx)).add (Bound.const 1)) ?_ ?_
  · intro i u v hu _
    simp only [F,pack_length,Nat.size_eq_bits_len]
    have hq := Nat.size_le_size ((Nat.div_le_self u (b i)).trans hu)
    have hr := Nat.size_le_size ((Nat.mod_le u (b i)).trans hu)
    omega
  intro J f w u v d e m sw inp h hd _
  have hq : BN m w (fun j => u j / b (f j)) := P.fst h
  have hr : BN m w (fun j => u j % b (f j)) := P.snd h
  have hy : BN m w (fun j => b (f j)) := inp.trans (P.sub f hb)
  have hz := hr.join hd
  have bit : PB m w (fun j => Binary.quotientBit (b (f j)) (Nat.bit (d j) (u j % b (f j)))) :=
    (P.ite hy.zero_test (P.const [false]) (hy.le hz sw)).congr
      (fun j => by by_cases z : b (f j) = 0 <;> simp [Binary.quotientBit,z])
  refine ((hq.join bit).pair (BN.cond bit (hz.sub hy sw) hz)).congr ?_
  intro j
  simp only [F,(Binary.quotient_step (d j) (u j) (b (f j))).1,
    (Binary.quotient_step (d j) (u j) (b (f j))).2]

theorem BN.div (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    BN n x (fun i => a i / b i) := (ha.divmod hb hx).fst

theorem BN.mod (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    BN n x (fun i => a i % b i) := (ha.divmod hb hx).snd


namespace Binary

def two (a b : ℕ) : ℕ × ℕ :=
  let t := a % b
  (if t = 0 then b else t, if t = 0 then 0 else b % t)

theorem two_gcd (a b : ℕ) : Nat.gcd (two a b).1 (two a b).2 = Nat.gcd a b := by
  rw [Nat.gcd_comm a b, Nat.gcd_rec b a]
  unfold two
  by_cases h : a % b = 0
  · simp [h]
  simp only [h,↓reduceIte]
  rw [Nat.gcd_comm,Nat.gcd_rec (a%b) b]

theorem two_size (a b : ℕ) :
    (two a b).1 ≤ max a b ∧ 2*(two a b).2 ≤ b := by
  let t := a%b
  unfold two
  by_cases ht : t=0
  · simp [show a%b=0 from ht]
  simp only [show a%b≠0 from ht,↓reduceIte]
  refine ⟨(Nat.mod_le a b).trans (le_max_left ..),?_⟩
  have le := Nat.mod_lt b (Nat.pos_of_ne_zero ht)
  change 2*(b%t) ≤ b
  by_cases h : 2*t ≤ b
  · omega
  by_cases hb : b=0
  · simp [hb]
  have lt : t < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  rw [Nat.mod_eq_sub_mod lt.le,Nat.mod_eq_of_lt (show b-t<t by omega)]
  omega

def euclid (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,b)
  | k+1 => two (euclid a b k).1 (euclid a b k).2

theorem euclid_gcd (a b k : ℕ) :
    Nat.gcd (euclid a b k).1 (euclid a b k).2 = Nat.gcd a b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [euclid,two_gcd,ih]

theorem euclid_size (a b k : ℕ) :
    (euclid a b k).1 ≤ max a b ∧ (euclid a b k).2 ≤ b ∧
      2^k * (euclid a b k).2 ≤ b := by
  induction k with
  | zero => simp [euclid]
  | succ k ih =>
    rw [euclid,pow_succ,mul_assoc]
    obtain ⟨h1,h2⟩ := two_size (euclid a b k).1 (euclid a b k).2
    exact ⟨h1.trans (max_le ih.1 (ih.2.1.trans (le_max_right ..))),
      by omega, (Nat.mul_le_mul_left _ h2).trans ih.2.2⟩

theorem euclid_finish (a b : ℕ) :
    (euclid a b b.bits.length).1 = Nat.gcd a b := by
  rw [Nat.size_eq_bits_len]
  have hz : (euclid a b b.size).2 = 0 := by
    by_contra! h
    have t := Nat.mul_le_mul_left (2^b.size) (Nat.pos_of_ne_zero h)
    change 2^b.size*1 ≤ _ at t
    rw [mul_one] at t
    exact (Nat.lt_size_self b).not_ge (t.trans (euclid_size a b b.size).2.2)
  have h := euclid_gcd a b b.size
  rwa [hz,Nat.gcd_zero_right] at h

end Binary

theorem BN.gcd (ha : BN n x a) (hb : BN n x b) (hx : Sized n x) :
    BN n x (fun i => Nat.gcd (a i) (b i)) := by
  let t (i : I) := (b i).bits
  let u (i : I) (k : ℕ) := Binary.euclid (a i) (b i) k
  let st (i : I) (k : ℕ) := packWord (u i k).1.bits (u i k).2.bits
  let f (p : Steps t) := p.1.1
  have bd : Bound (fun p : Steps t => n p.1.1)
      (fun p => (st p.1.1 p.1.2).length) := by
    have s := ((((Bound.const 2).mul ((ha.size_bound hx).add (hb.size_bound hx))).add
      (Bound.const 1)).add (hb.size_bound hx)).sub f
    refine s.mono ?_
    intro p
    obtain ⟨h1,h2,_⟩ := Binary.euclid_size (a (f p)) (b (f p)) p.1.2
    have he : (max (a (f p)) (b (f p))).size ≤ (a (f p)).size+(b (f p)).size := by
      rw [max_def]; split <;> omega
    have g := (Nat.size_le_size h1).trans he
    have h := Nat.size_le_size h2
    simp only [st,pack_length,Nat.size_eq_bits_len]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 g) le_rfl) h
  suffices h : P n x (fun i => st i (t i).length) by
    exact (P.fst h).congr (fun i => congrArg Nat.bits (Binary.euclid_finish _ _))
  refine P.loop st hb (ha.pair hb) bd ?_
  let m (p : Steps t) := n (f p)
  let w (p : Steps t) := packWord (x (f p)) (st (f p) p.1.2)
  have sw : Sized m w := Sized.pair (hx.sub f) (z:=fun p => st (f p) p.1.2) bd
  have r : P m w (fun p => st (f p) p.1.2) := P.snd P.input
  have g : BN m w (fun p => (u (f p) p.1.2).1) := P.fst r
  have h : BN m w (fun p => (u (f p) p.1.2).2) := P.snd r
  have d := g.mod h sw
  refine ((BN.cond d.zero_test h d).pair
    (BN.cond d.zero_test (BN.const 0) (h.mod d sw))).congr ?_
  intro p
  simp only [st,u,f,Binary.euclid,Binary.two,decide_eq_true_eq]


end P004.Paper.Poly
