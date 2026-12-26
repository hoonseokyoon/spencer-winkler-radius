/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.BitReplaySize
public import SpencerWinkler.SynthesisPoly

@[expose] public section

/-! One simultaneous forward update, including the injection at edge zero.
The vector is stored as a finite sequence with an implicit zero tail. -/
namespace P004.Paper.Synthesis
open Poly
variable {I J : Type} {n : I → ℕ} {x : I → W} {N j : I → ℕ}
variable {p : I → Vec} {b : I → Bool} {s : I → ℚ}
variable {xs : I → List ℕ}

structure Section (n : I → ℕ) (x : I → W) (N : I → ℕ) (p : I → Vec) : Prop where
  words : PL n x qword (fun i => row (N i) (p i))
  width : UN n x N
  stop : ∀ i, Stops (p i) (N i)

theorem Section.get (h : Section n x N p) (o : MathOps) (hj : UN n x j)
    (hx : Sized n x) : PQ n x (fun i => p i (j i)) := by
  apply P.branch (o.ult hj h.width hx)
  · let J := {i // decide (j i < N i) = true}
    have eq (i : J) : j i.val < N i.val := of_decide_eq_true i.property
    have w : PL (fun i : J => n i.val) (fun i => x i.val) qword
        (fun i => row (N i.val) (p i.val)) := h.words.sub Subtype.val
    exact (w.get (hj.sub Subtype.val) (fun i => by simpa [row] using eq i)
      (hx.sub Subtype.val)).congr (fun i => by simp [row])
  exact (P.const (qword 0)).congr (fun i => by
    dsimp only; rw [h.stop i.val _ (le_of_not_gt (of_decide_eq_false i.property))])

theorem Section.gap (h : Section n x N p) (o : MathOps) (hj : UN n x j)
    (hx : Sized n x) : PQ n x (fun i => rgap (p i) (j i)) :=
  o.div (o.sub (h.get o hj hx) (h.get o (o.uadd hj (un_const 1) hx) hx) hx) (PQ.const 2) hx

theorem Section.flux (h : Section n x N p) (o : MathOps)
    (hb : PB n x b) (hs : PQ n x s) (hj : UN n x j) (hx : Sized n x) :
    PQ n x (fun i => rflow (p i) (b i) (s i) (j i)) := by
  have prev := o.usub hj (un_const 1) hx
  have hg := h.gap o prev hx
  have half := q_if (o.le hs hg hx) hs hg
  have hm : PQ n x (fun i => min (s i) (rgap (p i) (j i-1))) :=
    half.congr (fun i => by dsimp only; rw [min_def])
  have cap := q_if (pb_eq (o.odd prev hx) hb) hm (PQ.const 0)
  have injection := q_switch hb hs (PQ.const 0)
  refine (q_if (o.ueq hj (un_const 0) hx) injection cap).congr ?_
  intro i
  dsimp only
  cases j i <;> simp [rflow]
  rfl

theorem Section.step (h : Section n x N p) (o : MathOps)
    (hb : PB n x b) (hs : PQ n x s) (hj : UN n x j) (hx : Sized n x) :
    PQ n x (fun i => rstep (p i) (b i) (s i) (j i)) :=
  o.sub (o.add (h.get o hj hx) (h.flux o hb hs hj hx) hx)
    (h.flux o hb hs (o.uadd hj (un_const 1) hx) hx) hx

theorem Section.next (h : Section n x N p) (o : MathOps)
    (hb : PB n x b) (hs : PQ n x s) (hx : Sized n x) :
    PL n x qword (fun i => row (N i) (rstep (p i) (b i) (s i))) := by
  refine PL.tabulate (fun i => rstep (p i) (b i) (s i)) h.width ?_ hx
  let a (j : Index N) := j.1.1
  let X (j : Index N) := packWord (x (a j)) (unary j.1.2)
  have id : P (fun j => n (a j)) X X := P.input
  have sec : Section (fun j => n (a j)) X (fun j => N (a j)) (fun j => p (a j)) :=
    ⟨id.fst.trans (h.words.sub a),id.fst.trans (h.width.sub a),fun j => h.stop _⟩
  exact sec.step o (b:=fun j => b (a j)) (s:=fun j => s (a j)) (j:=fun j : Index N => j.1.2)
    (id.fst.trans (hb.sub a)) (id.fst.trans (hs.sub a)) id.snd (size_index h.width hx)

theorem replay_start (o : MathOps) (hn : UN n x N) (hx : Sized n x) :
    P n x (fun i => replayWord (N i) []) := by
  have hz : rstate [] = unit 0 := by
    funext i
    cases i <;> simp [rstate,unit,rstep,rflow,rgap]
  have hu := unit_poly o (un_const 0) hn hx
  refine (hu.pair (P.const (packWord (qword (elapsed [])) (many tickWord (replay []))))).congr ?_
  intro i
  rw [replayWord,hz]

theorem replay_step (o : MathOps) (hn : UN n x N)
    (limit : ∀ i, (xs i).length < N i) (hj : UN n x j)
    (h : P n x (fun i => replayWord (N i) (xs i))) (hx : Sized n x) :
    P n x (fun i => replayWord (N i) (j i :: xs i)) := by
  have sec : Section n x N (fun i => rstate (xs i)) :=
    ⟨h.fst,hn,fun i k hk => rstate_stop _ _ ((limit i).trans_le hk)⟩
  have hd := sec.gap o hj hx
  have hb : PB n x (fun i => side (j i)) := o.odd hj hx
  have new := sec.next o hb hd hx
  have oldTime : PQ n x (fun i => elapsed (xs i)) := h.snd.fst
  have oldPath : PL n x tickWord (fun i => replay (xs i)) := h.snd.snd
  have nextTime := o.add oldTime hd hx
  have nextPath := oldPath.append (PL.cons (u:=fun i => (side (j i),rgap (rstate (xs i)) (j i)))
    (hb.push hd) PL.nil)
  refine (new.pair (nextTime.pair nextPath)).congr ?_
  intro i
  simp only [replayWord,elapsed,rstate,replay,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_singleton]

theorem replay_sized (hn : Bound n N) (hs : Bound n (fun i => (xs i).length)) :
    Sized n (fun i => replayWord (N i) (xs i)) := by
  have ud := ((Bound.const 6).mul hs).add (Bound.const 5)
  have ut := ((Bound.const 6).mul hs).add (Bound.const 6)
  refine Sized.pair (y:=fun i => many qword (row (N i) (rstate (xs i))))
    (z:=fun i => packWord (qword (elapsed (xs i))) (many tickWord (replay (xs i)))) ?_
    (Sized.pair (y:=fun i => qword (elapsed (xs i))) (z:=fun i => many tickWord (replay (xs i)))
      (ud.mono fun i => elapsed_size _) ?_)
  · refine (hn.mul (((Bound.const 2).mul ud).add (Bound.const 2))).mono ?_
    intro i
    have h : ∀ a ∈ row (N i) (rstate (xs i)), (qword a).length ≤ 6*(xs i).length + 5 := by
      intro a ha
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
      exact state_size _ _
    simpa only [row,List.length_map,List.length_range] using many_length h
  · refine ((hs.add (Bound.const 1)).mul (((Bound.const 2).mul ut).add (Bound.const 2))).mono ?_
    intro i
    simpa only [replay_length] using many_length (tick_size (xs i))

end P004.Paper.Synthesis
