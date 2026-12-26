/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisPoly
public import SpencerWinkler.ExactOutput
public import SpencerWinkler.BitAdd

@[expose] public section

/-! Bit cost of searching the best rational row price. The register stores
the current lower endpoint and the dyadic increment, as two rationals. -/
namespace P004.Paper.Synthesis
open Poly Search
variable {I : Type} {n : I → ℕ} {x : I → W} {L : I → ℕ}

theorem price_nat (hL : UN n x L) (hx : Sized n x) :
    PQ n x (fun i => (L i : ℚ)) := by
  exact (P.cons false ((BN.of_unary hL hx).pair (BN.const 1))).congr
    (fun i => by simp [qword]; exact decide_eq_false (by omega))

theorem base_poly (o : MathOps) (hL : UN n x L) (hx : Sized n x) :
    PQ n x (fun i => base (L i)) :=
  o.div (PQ.const 1) (o.mul (PQ.const 64) (price_nat hL hx) hx) hx

theorem depth_poly (o : MathOps) (hL : UN n x L) (hx : Sized n x) :
    UN n x (fun i => depth (L i)) :=
  o.uadd (o.umul (un_const 4) (fuel_poly o hL hx) hx) (un_const 1) hx

def endpoint (L k : ℕ) := lower (base L) (test L) k
def mesh (k : ℕ) := 1/(2:ℚ)^k
def register (L k : ℕ) := packWord (qword (endpoint L k)) (qword (mesh k))

theorem mesh_next (k : ℕ) : mesh (k+1) = mesh k / 2 := by
  rw [mesh,mesh,pow_succ,div_div]

theorem endpoint_grid (L k : ℕ) :
    Grid ((base L).den * 2^k) (endpoint L k) ∧
    Grid ((base L).den * 2^k) (mesh k) := by
  induction k with
  | zero =>
    simp [endpoint,lower,price,Search.code,mesh,Grid]
  | succ k ih =>
    have g : Grid ((base L).den * 2^(k+1)) (mesh (k+1)) := by
      rw [mesh_next,pow_succ,← mul_assoc]
      exact ih.2.half
    have u : Grid ((base L).den * 2^(k+1)) (endpoint L k) := by
      rw [pow_succ,← mul_assoc]
      exact ih.1.double
    refine ⟨?_,g⟩
    rw [endpoint,one_step]
    split
    · exact u.add g
    exact u

theorem endpoint_range (L k : ℕ) : 0 ≤ endpoint L k ∧ endpoint L k ≤ 2 := by
  have b0 : 0 ≤ base L := by unfold base; positivity
  have b1 : base L ≤ 1 := by
    cases L with
    | zero => simp [base]
    | succ L =>
      have one : (1:ℚ) ≤ L+1 := by simp
      simp only [base,Nat.cast_succ]
      exact div_le_self zero_le_one (by linarith)
  refine ⟨b0.trans (lower_le ..),?_⟩
  have small := code_small (base L) (test L) k
  have hs : ((Search.code (base L) (test L) k:ℕ):ℚ) / 2^k ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast small.le)
  unfold endpoint lower price
  linarith

theorem register_len (L k : ℕ) :
    (register L k).length ≤ 3 * (3*((base L).den.bits.length + k + 1) + 2) + 1 := by
  have h (x : ℚ) (g : Grid ((base L).den * 2^k) x) (h0 : 0 ≤ x) (h1 : x ≤ 2) :
      (qword x).length ≤ 3*((base L).den.bits.length + k + 1) + 2 := by
    have hn : (x.num:ℚ) ≤ (x.den:ℚ)*2 := by
      rw [← Rat.den_mul_eq_num]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hn' : x.num ≤ (x.den:ℤ)*2 := by exact_mod_cast hn
    have nonneg := Rat.num_nonneg.mpr h0
    have le : x.num.natAbs ≤ x.den*2 := by omega
    have dp := Nat.pos_of_ne_zero (base L).den_ne_zero
    have den := Nat.le_of_dvd (by positivity) g
    have num := le.trans (Nat.mul_le_mul_right 2 den)
    have lim : ((base L).den * 2^k).size = (base L).den.size + k := by
      rw [← Nat.shiftLeft_eq,Nat.size_shiftLeft (base L).den_ne_zero]
    have lim' : ((base L).den * 2^k * 2).size = (base L).den.size + (k+1) := by
      rw [mul_assoc,← pow_succ,← Nat.shiftLeft_eq,Nat.size_shiftLeft (base L).den_ne_zero]
    have a := Nat.size_le_size num
    have b := Nat.size_le_size den
    simp only [qword_length,Nat.size_eq_bits_len]
    omega
  have a := h _ (endpoint_grid L k).1 (endpoint_range L k).1 (endpoint_range L k).2
  have b := h _ (endpoint_grid L k).2 (by unfold mesh; positivity) (by
    unfold mesh
    exact (div_le_self zero_le_one (one_le_pow₀ (by norm_num))).trans (by norm_num))
  rw [register, pack_length]
  omega



theorem register_step {t : I → ℕ} (o : MathOps) (hL : UN n x L)
    (prec : P n x (fun i => register (L i) (t i))) (hx : Sized n x) :
    P n x (fun i => register (L i) (t i+1)) := by
  have old : PQ n x (fun i => endpoint (L i) (t i)) := prec.fst
  have delta : PQ n x (fun i => mesh (t i)) := prec.snd
  have next : PQ n x (fun i => mesh (t i+1)) :=
    (o.div delta (PQ.const 2) hx).congr (fun i => by dsimp only; rw [mesh_next])
  have trial := o.add old next hx
  have cmp := (generate_poly o hL trial hx).2.2
  refine ((q_switch cmp trial old).pair next).congr ?_
  intro i
  dsimp only [register]
  rw [endpoint,endpoint,one_step]
  rfl

theorem price_poly (o : MathOps) (hL : UN n x L) (hx : Sized n x) :
    PQ n x (fun i => priceAt (L i)) := by
  let d (i : I) := depth (L i)
  let u (i : I) (k : ℕ) := register (L i) k
  let a := fun j : Index d => j.1.1
  have hd : UN n x d := depth_poly o hL hx
  have ht : Bound (fun j => n (a j)) (fun j => j.1.2) :=
    ((hd.bound hx).sub a).mono (fun j => j.2.le)
  have hs : Sized (fun j : Index d => n (a j)) (fun j => u (a j) j.1.2) := by
    have b := ((denom_bound (base_poly o hL hx) hx).sub a).add ht
    have k := ((Bound.const 3).mul (b.add (Bound.const 1))).add (Bound.const 2)
    refine (((Bound.const 3).mul k).add (Bound.const 1)).mono ?_
    intro j
    exact register_len _ _
  suffices p : P n x (fun i => u i (d i)) from p.fst
  refine P.iter u hd ?_ hs ?_ hx
  · exact ((base_poly o hL hx).pair (PQ.const 1)).congr (fun i => by
      simp [u,register,endpoint,lower,price,Search.code,mesh])
  let X (j : Index d) := packWord (x (a j)) (packWord (unary j.1.2) (u (a j) j.1.2))
  have id : P (fun j => n (a j)) X X := P.input
  exact register_step (L:=fun j => L (a j)) (t:=fun j : Index d => j.1.2) o
    (id.fst.trans (hL.sub a)) id.snd.snd (size_pair_index (u:=u) hd hx hs)

theorem selected_poly (o : MathOps) (hL : UN n x L) (hx : Sized n x) :
    PL n x unary (fun i => selected (L i)) :=
  (generate_poly o hL (price_poly o hL hx) hx).2.1

end P004.Paper.Synthesis
