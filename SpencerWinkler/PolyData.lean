/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.WordPoly

@[expose] public section

namespace P004.Paper.Poly
variable {I : Type} {n : I → ℕ} {x y z : I → W}
def qword (r : ℚ) : W := decide (r.num < 0) :: packWord r.num.natAbs.bits r.den.bits
def unary (k : ℕ) := List.replicate k true
def many {A : Type} (f : A → W) : List A → W
  | [] => []
  | a::l => true :: packWord (f a) (many f l)
abbrev PQ (n : I → ℕ) (x : I → W) (a : I → ℚ) := P n x (fun i => qword (a i))
abbrev PL {A : Type} (n : I → ℕ) (x : I → W) (f : A → W) (a : I → List A) :=
  P n x (fun i => many f (a i))
abbrev Index (j : I → ℕ) := {p : I × ℕ // p.2 < j p.1}
variable {a b : I → ℚ} {A : Type} {f : A → W} {u : I → A} {l m : I → List A} {j : I → ℕ}

theorem qword_length (r : ℚ) : (qword r).length =
    2*r.num.natAbs.bits.length + 2 + r.den.bits.length := by
  rw [qword,List.length_cons,pack_length]; omega

theorem many_length {l : List A} {d : ℕ} (h : ∀ a ∈ l, (f a).length ≤ d) :
    (many f l).length ≤ l.length * (2*d+2) := by
  induction l with
  | nil => simp [many]
  | cons a l ih =>
    have p := ih (fun b hb => h b (by simp [hb]))
    have q := h a (by simp)
    rw [many,List.length_cons,List.length_cons,pack_length, Nat.add_mul, Nat.one_mul]
    omega

theorem many_append (f : A → W) (l m : List A) : many f (l ++ m) = many f l ++ many f m := by
  induction l <;> simp_all [many,packWord, List.append_assoc]

theorem PQ.const (r : ℚ) : PQ n x (fun _ => r) := P.const _
theorem PL.nil : PL n x f (fun _ => []) := P.nil
theorem PL.cons (hu : P n x (fun i => f (u i))) (hl : PL n x f l) :
    PL n x f (fun i => u i :: l i) := P.cons true (hu.pair hl)
theorem PL.append (hl : PL n x f l) (hm : PL n x f m) :
    PL n x f (fun i => l i ++ m i) :=
  (P.append hl hm).congr (fun _ => (many_append ..).symm)
theorem UN.bound (hj : UN n x j) (hx : Sized n x) : Bound n j := by
  simpa [Sized] using hj.size hx

theorem P.iter (u : I → ℕ → W) (hj : UN n x j) (hzero : P n x (fun i => u i 0))
    (hs : Sized (fun p : Index j => n p.1.1) (fun p => u p.1.1 p.1.2))
    (step : P (fun p : Index j => n p.1.1)
      (fun p => packWord (x p.1.1) (packWord (unary p.1.2) (u p.1.1 p.1.2)))
      (fun p => u p.1.1 (p.1.2+1))) (hx : Sized n x) : P n x (fun i => u i (j i)) := by
  let t (i : I) := unary (j i)
  let g (p : Steps t) : Index j := ⟨p.1,by simpa [t,unary] using p.2⟩
  let v (i : I) (k : ℕ) := packWord (unary k) (u i k)
  suffices h : P n x (fun i => v i (t i).length) by
    exact h.snd.congr (fun i => by simp [t,unary])
  refine P.loop v hj (P.pair .nil hzero) ?_ ?_
  · have a : Sized (fun p : Steps t => n p.1.1) (fun p => unary p.1.2) :=
      ((hj.size hx).sub (fun p : Steps t => p.1.1)).mono
        (fun p => by simpa [unary,t] using p.2.le)
    exact a.pair (z:=fun p => u p.1.1 p.1.2) (hs.sub g)
  · exact (P.cons true (P.snd P.input).fst).pair (step.sub g)

theorem PL.get (hl : PL n x f l) (hj : UN n x j) (h : ∀ i, j i < (l i).length)
    (hx : Sized n x) : P n x (fun i => f ((l i)[j i]'(h i))) := by
  let v (i : I) (k : ℕ) := many f ((l i).drop k)
  have aux (i : I) (k : ℕ) (hk : k < (l i).length) :
      v i k = true :: packWord (f (l i)[k]) (v i (k+1)) := by
    unfold v; rw [List.drop_eq_getElem_cons hk, many]
  suffices t : P n x (fun i => v i (j i)) by
    have p := t.congr (fun i => aux i _ (h i))
    exact p.tail.fst
  refine P.iter v hj (hl.congr (fun i => by simp [v])) ?_ ?_ hx
  · refine ((hl.size hx).sub (fun p : Index j => p.1.1)).mono ?_
    intro p
    change (many f ((l p.1.1).drop p.1.2)).length ≤ (many f (l p.1.1)).length
    have eq := many_append f ((l p.1.1).take p.1.2) ((l p.1.1).drop p.1.2)
    rw [List.take_append_drop] at eq
    rw [eq, List.length_append]; omega
  · have t : P (fun p : Index j => n p.1.1)
        (fun p => packWord (x p.1.1) (packWord (unary p.1.2) (v p.1.1 p.1.2)))
        (fun p => v p.1.1 p.1.2) := P.input.snd.snd
    exact (t.congr (fun p => aux p.1.1 p.1.2 (p.2.trans (h _)))).tail.snd

theorem size_index (hj : UN n x j) (hx : Sized n x) :
    Sized (fun p : Index j => n p.1.1)
      (fun p => packWord (x p.1.1) (unary p.1.2)) := by
  refine Sized.pair (hx.sub (fun p : Index j => p.1.1)) ?_
  exact ((hj.bound hx).sub (fun p : Index j => p.1.1)).mono
    (fun p => by simpa [unary] using p.2.le)

theorem PL.tabulate (v : I → ℕ → A) (hj : UN n x j)
    (h : P (fun p : Index j => n p.1.1) (fun p => packWord (x p.1.1) (unary p.1.2))
      (fun p => f (v p.1.1 p.1.2))) (hx : Sized n x) :
    PL n x f (fun i => (List.range (j i)).map (v i)) := by
  let u (i : I) (k : ℕ) := many f ((List.range k).map (v i))
  refine P.iter u hj (by simp [u]; exact PL.nil) ?_ ?_ hx
  · obtain ⟨d,hd⟩ := h.size (size_index hj hx)
    have t : Bound n (fun i => (n i+2)^d) := ⟨d,fun _ => le_rfl⟩
    have g := (hj.bound hx).mul (((Bound.const 2).mul t).add (Bound.const 2))
    refine (g.sub (fun p : Index j => p.1.1)).mono ?_
    intro p
    refine le_trans (many_length (f:=f) (d:=(n p.1.1+2)^d)
      (l:=(List.range p.1.2).map (v p.1.1)) ?_) ?_
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      exact hd ⟨(p.1.1,k),(List.mem_range.mp hk).trans p.2⟩
    · rw [List.length_map,List.length_range]
      exact Nat.mul_le_mul_right _ p.2.le
  · let X (p : Index j) := packWord (x p.1.1) (packWord (unary p.1.2) (u p.1.1 p.1.2))
    have a : P (fun p : Index j => n p.1.1) X X := P.input
    have b := (a.fst.pair a.snd.fst).trans h
    have c := a.snd.snd.append (P.cons true (b.pair P.nil))
    exact c.congr (fun p => by simp [u,List.range_succ,many_append,many])

end P004.Paper.Poly
