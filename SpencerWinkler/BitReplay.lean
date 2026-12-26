/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.BitReplayStep
public import SpencerWinkler.Serialize

@[expose] public section

/-! Reverse traversal of the pivot list. The loop stores only the
current rational score vector, elapsed time and attack already emitted. -/
namespace P004.Paper.Synthesis
open Poly
variable {I : Type} {n : I → ℕ} {x : I → W} {L : I → ℕ} {xs : I → List ℕ}

theorem replay_word_poly (o : MathOps) (hL : UN n x L) (hxs : PL n x unary xs)
    (lim : ∀ i, (xs i).length ≤ fuel (L i)) (hx : Sized n x) :
    P n x (fun i => replayWord (width (L i)) (xs i)) := by
  let N (i : I) := width (L i)
  let K (i : I) := (xs i).length
  let tailAt (i : I) (t : ℕ) := (xs i).drop (K i - t)
  let u (i : I) (t : ℕ) := replayWord (N i) (tailAt i t)
  have hN : UN n x N := width_poly o hL hx
  have hK : UN n x K := hxs.length hx
  let f (p : Index K) := p.1.1
  let j (p : Index K) := p.1.2
  let m (p : Index K) := n (f p)
  let ys (p : Index K) := tailAt (f p) (j p)
  have bk : Bound m (fun p => (ys p).length) :=
    ((hK.bound hx).sub f).mono (by intro p; simp [ys,tailAt,K])
  have hs : Sized m (fun p => u (f p) (j p)) :=
    replay_sized (xs:=ys) ((hN.bound hx).sub f) bk
  suffices h : P n x (fun i => u i (K i)) by
    exact h.congr (fun i => by simp [u,tailAt,N])
  refine P.iter u hK ?_ hs ?_ hx
  · exact (replay_start o hN hx).congr (fun i => by simp [u,tailAt,K])
  let X (p : Index K) := packWord (x (f p)) (packWord (unary (j p)) (u (f p) (j p)))
  let r (p : Index K) := K (f p) - (j p + 1)
  have size : Sized m X := size_pair_index (u:=u) hK hx hs
  have id : P m X X := P.input
  have ht : UN m X j := id.snd.fst
  have hN' : UN m X (fun p => N (f p)) := id.fst.trans (hN.sub f)
  have hK' : UN m X (fun p => K (f p)) := id.fst.trans (hK.sub f)
  have rem : UN m X r := o.usub hK' (o.uadd ht (un_const 1) size) size
  have edge : ∀ p, r p < (xs (f p)).length := by
    intro p
    have hp : j p < K (f p) := p.2
    change r p < K (f p)
    unfold r; omega
  have orig : PL m X unary (fun p => xs (f p)) := id.fst.trans (hxs.sub f)
  have hr : UN m X (fun p => (xs (f p))[r p]'(edge p)) := orig.get rem edge size
  have hstop (p : Index K) : (ys p).length < N (f p) := by
    have h := lim (f p)
    simp only [ys,tailAt,List.length_drop,N,width]
    omega
  refine (replay_step o hN' hstop hr id.snd.snd size).congr ?_
  intro p
  have hp : j p < K (f p) := p.2
  have heq : K (f p) - j p = r p+1 := by unfold r; omega
  have htail : tailAt (f p) (j p+1) = (xs (f p))[r p] :: ys p := by
    change (xs (f p)).drop (r p) = (xs (f p))[r p] :: (xs (f p)).drop (K (f p)-j p)
    rw [heq,List.drop_eq_getElem_cons (edge p)]
  change replayWord (N (f p)) ((xs (f p))[r p] :: ys p) = replayWord (N (f p)) (tailAt (f p) (j p+1))
  rw [htail]

/-- The zero-tail convention actually permits any pivot index.
The bound on the number of pivots controls the score support. -/
theorem replay_poly (o : Poly.MathOps) (hL : UN n x L) (hxs : PL n x unary xs)
    (lim : ∀ i, (xs i).length ≤ fuel (L i)) (_ix : ∀ i, ∀ r ∈ xs i, r < width (L i))
    (hx : Sized n x) :
    PQ n x (fun i => ratio (L i) (xs i)) ∧
    PL n x (fun a : Bool × ℚ => a.1 :: qword a.2) (fun i => replay (xs i)) := by
  have word := replay_word_poly o hL hxs lim hx
  have sec : Section n x (fun i => width (L i)) (fun i => rstate (xs i)) := by
    refine ⟨word.fst,width_poly o hL hx,?_⟩
    intro i k hk
    have := lim i
    apply rstate_stop
    unfold width at hk
    omega
  have timeQ : PQ n x (fun i => elapsed (xs i)) := word.snd.fst
  exact ⟨o.div (sec.get o hL hx) timeQ hx, word.snd.snd⟩

end P004.Paper.Synthesis
