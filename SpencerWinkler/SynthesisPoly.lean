/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisUpdate

@[expose] public section

/-! Uniform polynomial bit cost of the deterministic backward test,
parametrized by the elementary arithmetic implementations. -/
namespace P004.Paper.Synthesis
open Poly

variable {I : Type} {n : I → ℕ} {x : I → W} {N L t : I → ℕ} {c : I → ℚ}

theorem fuel_poly (o : MathOps) (hL : UN n x L) (hx : Sized n x) :
    UN n x (fun i => fuel (L i)) := by
  have y := o.umul (un_const 64) hL hx
  exact (o.umul (un_const 72) (o.umul y y hx) hx).congr (fun i => by simp [fuel,pow_two])

theorem width_poly (o : MathOps) (hL : UN n x L) (hx : Sized n x) :
    UN n x (fun i => width (L i)) :=
  o.uadd (o.uadd hL (un_const 1) hx) (o.uadd (fuel_poly o hL hx) (un_const 2) hx) hx

theorem unit_poly (o : MathOps) (hL : UN n x L) (hN : UN n x N) (hx : Sized n x) :
    PL n x qword (fun i => row (N i) (unit (L i))) := by
  refine PL.tabulate (fun i => unit (L i)) hN ?_ hx
  let a := fun i : Index N => i.1.1
  let X (j : Index N) := packWord (x (a j)) (unary j.1.2)
  have id : P (fun j => n (a j)) X X := P.input
  have cmp := o.ueq (a:=fun j : Index N => j.1.2) (b:=fun j => L (a j))
    id.snd (id.fst.trans (hL.sub a)) (size_index hN hx)
  exact q_if cmp (PQ.const 1) (PQ.const 0)

theorem start_poly (o : MathOps) (hL : UN n x L) (hx : Sized n x) :
    P n x (fun i => code (width (L i)) (beginAt (L i))) := by
  have hp := unit_poly o hL (width_poly o hL hx) hx
  have hb := o.odd (o.usub hL (un_const 1) hx) hx
  exact hp.pair (hb.pair (P.nil.pair P.nil))

theorem denom_bound (hc : PQ n x c) (hx : Sized n x) :
    Bound n (fun i => (c i).den.bits.length) := by
  refine (hc.size hx).mono ?_
  intro i
  rw [qword_length]
  omega

theorem total_bound (hN : Bound n N) (ht : Bound n t)
    (hd : Bound n (fun i => (c i).den.bits.length)) :
    Bound n (fun i => totalLen (N i) (c i) (t i)) := by
  have w := ((Bound.const 3).mul (hd.add ht)).add (Bound.const 2)
  have r := hN.mul (((Bound.const 2).mul w).add (Bound.const 2))
  have rs := ht.mul (((Bound.const 2).mul r).add (Bound.const 2))
  have cs := ht.mul (((Bound.const 2).mul hN).add (Bound.const 2))
  exact (((Bound.const 2).mul r).add (Bound.const 1)).add
    ((Bound.const 3).add ((((Bound.const 2).mul rs).add (Bound.const 1)).add cs))

theorem stage_source (o : MathOps) (hL : UN n x L) (hc : PQ n x c) (hx : Sized n x)
    (ht : Bound n t) (le : ∀ i, t i ≤ fuel (L i))
    (hh : P n x (fun i => code (width (L i)) (stage (L i) (c i) (t i)))) :
    Source n x (fun i => width (L i)) (fun i => (c i).den*2^(t i))
      (fun i => (stage (L i) (c i) (t i)).p) := by
  have inv (i : I) := stage_inv (L i) (c i) (le i)
  refine ⟨hh.fst,width_poly o hL hx,?_,?_,fun i => (inv i).rowOk,fun i => (inv i).grid⟩
  · refine ((denom_bound hc hx).add ht).mono ?_
    intro i
    rw [← Nat.shiftLeft_eq,Nat.size_shiftLeft (c i).den_ne_zero,Nat.size_eq_bits_len]
  intro i
  exact Nat.mul_pos (Nat.pos_of_ne_zero (c i).den_ne_zero) (by positivity)

theorem stage_poly (o : MathOps) (hL : UN n x L) (hc : PQ n x c) (hx : Sized n x) :
    P n x (fun i => code (width (L i)) (stage (L i) (c i) (fuel (L i)))) := by
  let u (i : I) (k : ℕ) := code (width (L i)) (stage (L i) (c i) k)
  let f (i : I) := fuel (L i)
  let a := fun i : Index f => i.1.1
  have hf : UN n x f := fuel_poly o hL hx
  have ht : Bound (fun j => n (a j)) (fun j => j.1.2) :=
    ((hf.bound hx).sub a).mono (fun j => j.2.le)
  have hs : Sized (fun j : Index f => n (a j)) (fun j => u (a j) j.1.2) := by
    have N := ((width_poly o hL hx).bound hx).sub a
    have d := (denom_bound hc hx).sub a
    refine (total_bound (c:=fun j => c (a j)) N ht d).mono ?_
    intro j
    exact (stage_inv (L (a j)) (c (a j)) j.2.le).code_len
  refine P.iter u hf (start_poly o hL hx) hs ?_ hx
  let X (j : Index f) := packWord (x (a j)) (packWord (unary j.1.2) (u (a j) j.1.2))
  have id : P (fun j => n (a j)) X X := P.input
  have size : Sized (fun j => n (a j)) X := size_pair_index (u:=u) hf hx hs
  have cost : PQ (fun j => n (a j)) X (fun j => c (a j)) := id.fst.trans (hc.sub a)
  have list : UN (fun j => n (a j)) X (fun j => L (a j)) := id.fst.trans (hL.sub a)
  have src := stage_source o list cost size ht (fun j => j.2.le) id.snd.snd
  exact advance_poly (state:=fun j : Index f => stage (L (a j)) (c (a j)) j.1.2)
    o src cost id.snd.snd size

theorem generate_poly {I : Type} {n : I → ℕ} {x : I → W} {L : I → ℕ} {c : I → ℚ}
    (o : MathOps) (hL : UN n x L) (hc : PQ n x c) (hx : Sized n x) :
    PL n x (many qword) (fun i => (generate (L i) (c i)).rows) ∧
    PL n x unary (fun i => (generate (L i) (c i)).cuts) ∧
    PB n x (fun i => (generate (L i) (c i)).over) := by
  simp only [generate_finish]
  let u (i : I) := stage (L i) (c i) (fuel (L i))
  have h := stage_poly o hL hc hx
  have f := (fuel_poly o hL hx).bound hx
  have src := stage_source o hL hc hx f (fun _ => le_rfl) h
  have rs : PL n x (many qword) (fun i => (u i).rows) := h.snd.snd.fst
  have rows := rs.append (PL.cons (u:=fun i => row (width (L i)) (u i).p) src.words PL.nil)
  have over := o.lt hc (src.get o (un_const 0) hx) hx
  exact ⟨rows,h.snd.snd.snd,over⟩

end P004.Paper.Synthesis
