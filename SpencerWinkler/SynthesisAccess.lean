/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.SynthesisState
public import SpencerWinkler.PolyOps

@[expose] public section

/-! Random access to rational rows, their rising differences and their
partial loads in the bit-cost programming model. The polynomial bound
on the common denominator is an invariant of the ghost states only. -/
namespace P004.Paper.Synthesis
open Poly
variable {I J : Type} {n : I → ℕ} {x : I → W} {N D r j L : I → ℕ}
variable {p : I → Vec} {b : I → Bool} {c : I → ℚ}

theorem un_const (k : ℕ) : UN n x (fun _ => k) := P.const _
theorem pb_const (b : Bool) : PB n x (fun _ => b) := P.const _

theorem p_switch {A : Type} {f : A → W} {u v : I → A} {g : I → Bool} (hg : PB n x g)
    (hu : P n x (fun i => f (u i))) (hv : P n x (fun i => f (v i))) :
    P n x (fun i => f (if g i then u i else v i)) :=
  (hg.ite hu hv).congr (fun i => by cases g i <;> rfl)

theorem q_switch {u v : I → ℚ} {g : I → Bool} (hg : PB n x g)
    (hu : PQ n x u) (hv : PQ n x v) :
    PQ n x (fun i => if g i then u i else v i) :=
  p_switch (f:=qword) (u:=u) (v:=v) hg hu hv

theorem q_if {u v : I → ℚ} {g : I → Prop} [DecidablePred g]
    (hg : PB n x (fun i => decide (g i))) (hu : PQ n x u) (hv : PQ n x v) :
    PQ n x (fun i => if g i then u i else v i) :=
  (q_switch hg hu hv).congr (fun i => by simp)

theorem pb_not (h : PB n x b) : PB n x (fun i => !b i) :=
  (h.ite (pb_const false) (pb_const true)).congr (fun i => by dsimp only; cases b i <;> rfl)

theorem pb_eq {d : I → Bool} (h : PB n x b) (g : PB n x d) :
    PB n x (fun i => decide (b i = d i)) :=
  (h.ite g (pb_not g)).congr (fun i => by dsimp only; cases b i <;> cases d i <;> rfl)

theorem size_pair_index {u : I → ℕ → W} (hj : UN n x j) (hx : Sized n x)
    (hs : Sized (fun p : Index j => n p.1.1) (fun p => u p.1.1 p.1.2)) :
    Sized (fun p : Index j => n p.1.1)
      (fun p => packWord (x p.1.1) (packWord (unary p.1.2) (u p.1.1 p.1.2))) := by
  have hi : Sized (fun p : Index j => n p.1.1) (fun p => unary p.1.2) :=
    ((hj.bound hx).sub (fun p : Index j => p.1.1)).mono
      (fun p => by simpa [unary] using p.2.le)
  exact Sized.pair (hx.sub (fun p : Index j => p.1.1)) (hi.pair hs)

structure Source (n : I → ℕ) (x : I → W) (N D : I → ℕ) (p : I → Vec) : Prop where
  words : PL n x qword (fun i => row (N i) (p i))
  width : UN n x N
  den : Bound n (fun i => (D i).size)
  pos : ∀ i, 0 < D i
  ok : ∀ i, GoodRow (p i) (N i)
  grid : ∀ i, GridRow (D i) (p i)

theorem Source.read (s : Source n x N D p) (a : J → I) {y : J → W}
    (h : P (fun j => n (a j)) y (fun j => x (a j))) :
    Source (fun j => n (a j)) y (fun j => N (a j)) (fun j => D (a j)) (fun j => p (a j)) :=
  ⟨h.trans (s.words.sub a),h.trans (s.width.sub a),s.den.sub a,
    fun j => s.pos (a j),fun j => s.ok (a j),fun j => s.grid (a j)⟩

theorem Source.get (s : Source n x N D p) (o : MathOps) (hj : UN n x j)
    (hx : Sized n x) : PQ n x (fun i => p i (j i)) := by
  apply P.branch (o.ult hj s.width hx)
  · let J := {i // decide (j i < N i) = true}
    have eq (i : J) : j i.val < N i.val := of_decide_eq_true i.property
    have w : PL (fun i : J => n i.val) (fun i => x i.val) qword
        (fun i => row (N i.val) (p i.val)) := s.words.sub Subtype.val
    exact (w.get (hj.sub Subtype.val) (fun i => by simpa [row] using eq i)
      (hx.sub Subtype.val)).congr (fun i => by simp [row])
  exact (P.const (qword 0)).congr (fun i => by
    dsimp only; rw [(s.ok i.val).stop _ (le_of_not_gt (of_decide_eq_false i.property))])

theorem Source.delta (s : Source n x N D p) (o : MathOps) (hj : UN n x j)
    (hx : Sized n x) : PQ n x (fun i => changeAt (p i) (j i)) :=
  o.sub (s.get o (o.uadd hj (un_const 1) hx) hx) (s.get o hj hx) hx

theorem Source.riseAt (s : Source n x N D p) (o : MathOps)
    (hb : PB n x b) (hj : UN n x j) (hx : Sized n x) :
    PQ n x (fun i => rise (p i) (b i) (j i)) := by
  have d := s.delta o hj hx
  have k := q_if (o.le (PQ.const 0) d hx) d (PQ.const 0)
  have m : PQ n x (fun i => max (changeAt (p i) (j i)) 0) :=
    k.congr (fun i => by dsimp only; rw [max_comm,max_def])
  exact q_if (pb_eq (o.odd hj hx) hb) m (PQ.const 0)

theorem Source.loadAt (s : Source n x N D p) (o : MathOps)
    (hb : PB n x b) (hr : UN n x r) (hx : Sized n x) :
    PQ n x (fun i => load (p i) (b i) (r i)) := by
  let u (i : I) (k : ℕ) := qword (load (p i) (b i) k)
  let a := fun i : Index r => i.1.1
  have hs : Sized (fun j : Index r => n (a j)) (fun j => u (a j) j.1.2) := by
    refine ((((Bound.const 2).mul s.den).add (Bound.const 2)).add s.den).sub a |>.mono ?_
    intro j
    obtain ⟨lo,hi⟩ := (s.ok (a j)).load_unit (b (a j)) j.1.2
    obtain ⟨l,h⟩ := ((s.grid (a j)).load_grid _ _).size (s.pos _) lo hi
    dsimp only [u]
    rw [qword_length,Nat.size_eq_bits_len,Nat.size_eq_bits_len]
    omega
  refine P.iter u hr ?_ hs ?_ hx
  · exact (q_switch hb (s.get o (un_const 0) hx) (PQ.const 0)).congr
      (fun i => by simp [u,load,root])
  let X (j : Index r) := packWord (x (a j)) (packWord (unary j.1.2) (u (a j) j.1.2))
  have id : P (fun j => n (a j)) X X := P.input
  have read := s.read a (y:=X) id.fst
  have size : Sized (fun j => n (a j)) X := size_pair_index (u:=u) hr hx hs
  have step := read.riseAt o (b:=fun j => b (a j)) (j:=fun j : Index r => j.1.2)
    (id.fst.trans (hb.sub a)) id.snd.fst size
  exact (o.add (a:=fun j : Index r => load (p (a j)) (b (a j)) j.1.2)
    id.snd.snd step size).congr (fun j => by simp only [u,a,load_succ])

end P004.Paper.Synthesis
