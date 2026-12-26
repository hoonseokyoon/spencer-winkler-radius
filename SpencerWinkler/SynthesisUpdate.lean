/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisAccess

@[expose] public section

/-! A scan for the last prefix at or below cost, followed by one
simultaneous row update. All loops read only previous encoded states. -/
namespace P004.Paper.Synthesis
open Poly
variable {I : Type} {n : I → ℕ} {x : I → W} {N D r j : I → ℕ}
variable {p : I → Vec} {b : I → Bool} {c : I → ℚ}

theorem Source.find (s : Source n x N D p) (o : MathOps)
    (hb : PB n x b) (hc : PQ n x c) (hx : Sized n x) :
    UN n x (fun i => index (p i) (b i) (c i) (N i)) := by
  let u (i : I) (k : ℕ) := unary (index (p i) (b i) (c i) k)
  let a := fun i : Index N => i.1.1
  have hs : Sized (fun j : Index N => n (a j)) (fun j => u (a j) j.1.2) := by
    refine ((s.width.bound hx).sub a).mono ?_
    intro j
    dsimp only [u]; rw [unary,List.length_replicate,index]
    exact (Nat.findGreatest_le _).trans j.2.le
  refine P.iter u s.width (by simp [u,index,unary]; exact P.nil) hs ?_ hx
  let X (j : Index N) := packWord (x (a j)) (packWord (unary j.1.2) (u (a j) j.1.2))
  have id : P (fun j => n (a j)) X X := P.input
  have read := s.read a (y:=X) id.fst
  have size : Sized (fun j => n (a j)) X := size_pair_index (u:=u) s.width hx hs
  have next : UN (fun j => n (a j)) X (fun j => j.1.2+1) := P.cons true id.snd.fst
  have step := read.loadAt o (b:=fun j => b (a j)) (id.fst.trans (hb.sub a)) next size
  have cmp := o.le step (b:=fun j => c (a j)) (id.fst.trans (hc.sub a)) size
  exact (cmp.ite next id.snd.snd).congr (fun j => by
    simp only [u,a,index,Nat.findGreatest_succ,decide_eq_true_eq,unary]
    split <;> rfl)

theorem Source.transferAt (s : Source n x N D p) (o : MathOps)
    (hb : PB n x b) (hc : PQ n x c) (hr : UN n x r) (hj : UN n x j)
    (hx : Sized n x) : PQ n x (fun i => send (p i) (b i) (c i) (r i) (j i)) := by
  have d := s.delta o hj hx
  have m := s.loadAt o hb (o.uadd hr (un_const 1) hx) hx
  have v := o.div (o.sub m hc hx) (PQ.const 2) hx
  have full := o.div d (PQ.const 2) hx
  have cut := q_if (o.ueq hj hr hx) v full
  have front := q_if (o.ult hj hr hx) (PQ.const 0) cut
  exact q_if (pb_eq (o.odd hj hx) hb) front (PQ.const 0)

theorem Source.nextAt (s : Source n x N D p) (o : MathOps)
    (hb : PB n x b) (hc : PQ n x c) (hr : UN n x r) (hj : UN n x j)
    (hx : Sized n x) : PQ n x (fun i => newRow (p i) (b i) (c i) (r i) (j i)) := by
  have left := s.transferAt o hb hc hr hj hx
  have right := s.transferAt o hb hc hr (o.usub hj (un_const 1) hx) hx
  have v := q_if (o.ueq hj (un_const 0) hx) (PQ.const 0) right
  have eq : PQ n x (fun i => back (send (p i) (b i) (c i) (r i)) (j i)) :=
    v.congr (fun i => by dsimp only; cases j i <;> simp [back])
  exact o.sub (o.add (s.get o hj hx) left hx) eq hx

theorem Source.nextRow (s : Source n x N D p) (o : MathOps)
    (hb : PB n x b) (hc : PQ n x c) (hr : UN n x r) (hx : Sized n x) :
    PL n x qword (fun i => row (N i) (newRow (p i) (b i) (c i) (r i))) := by
  refine PL.tabulate (fun i => newRow (p i) (b i) (c i) (r i)) s.width ?_ hx
  let a := fun i : Index N => i.1.1
  let X (j : Index N) := packWord (x (a j)) (unary j.1.2)
  have id : P (fun j => n (a j)) X X := P.input
  have read := s.read a (y:=X) id.fst
  exact read.nextAt o (b:=fun j => b (a j)) (c:=fun j => c (a j))
    (r:=fun j => r (a j)) (j:=fun j : Index N => j.1.2)
    (id.fst.trans (hb.sub a)) (id.fst.trans (hc.sub a)) (id.fst.trans (hr.sub a))
    id.snd (size_index s.width hx)

variable {state : I → State}

theorem advance_poly (o : MathOps)
    (s : Source n x N D (fun i => (state i).p)) (hc : PQ n x c)
    (hh : P n x (fun i => code (N i) (state i))) (hx : Sized n x) :
    P n x (fun i => code (N i) (advance (N i) (c i) (state i))) := by
  have hb : PB n x (fun i => (state i).b) := hh.snd.fst
  have rs : PL n x (many qword) (fun i => (state i).rows) := hh.snd.snd.fst
  have cs : PL n x unary (fun i => (state i).cuts) := hh.snd.snd.snd
  have stop := o.lt hc (s.get o (un_const 0) hx) hx
  have full := o.le (s.loadAt o hb s.width hx) hc hx
  let r := fun i => index (state i).p (state i).b (c i) (N i)
  have hr : UN n x r := s.find o hb hc hx
  have nr := s.nextRow o hb hc hr hx
  have rs' := rs.append (PL.cons (u:=fun i => row (N i) (state i).p) s.words PL.nil)
  have cs' := cs.append (PL.cons (u:=r) hr PL.nil)
  have out := nr.pair ((pb_not hb).pair (rs'.pair cs'))
  refine (stop.ite hh (full.ite hh out)).congr ?_
  intro i
  simp only [advance,decide_eq_true_eq,r]
  split
  · rfl
  split <;> rfl

end P004.Paper.Synthesis
