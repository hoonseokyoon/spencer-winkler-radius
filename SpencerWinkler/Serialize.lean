/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.PolyData

@[expose] public section

/-! Convert the internal list representation to the reviewed, prefix-free
    certificate format. Values are always normalized rationals. -/
namespace P004.Paper.Poly
variable {I : Type} {n : I → ℕ} {x : I → W}
variable {A : Type} {f g : A → W} {l : I → List A} {j : I → ℕ}

theorem many_lo (f : A → W) (l : List A) : l.length ≤ (many f l).length := by
  induction l with
  | nil => simp
  | cons a u ih => rw [List.length_cons,many,List.length_cons,pack_length]; omega

theorem PL.length (h : PL n x f l) (s : Sized n x) :
    UN n x (fun i => (l i).length) := by
  let t (i : I) := many f (l i)
  let rest (i : I) (k : ℕ) := many f ((l i).drop k)
  let count (i : I) (k : ℕ) := unary (min k (l i).length)
  let st (i : I) (k : ℕ) := packWord (rest i k) (count i k)
  suffices p : P n x (fun i => st i (t i).length) by
    exact p.snd.congr (fun i => by unfold count t; rw [min_eq_right (many_lo ..)]; rfl)
  refine P.loop st h ?_ ?_ ?_
  · exact (P.pair h .nil).congr (fun i => by simp [st,rest,count,unary])
  · have b := (h.size s).sub (fun p : Steps t => p.1.1)
    refine Sized.pair (y:=fun p : Steps t => rest p.1.1 p.1.2)
      (z:=fun p => count p.1.1 p.1.2) (b.mono ?_) (b.mono ?_)
    · intro p
      unfold rest
      have eq := many_append f ((l p.1.1).take p.1.2) ((l p.1.1).drop p.1.2)
      rw [List.take_append_drop] at eq
      change (many f ((l p.1.1).drop p.1.2)).length ≤ (many f (l p.1.1)).length
      rw [eq,List.length_append];omega
    · intro p
      simp only [count,unary,List.length_replicate]
      exact (min_le_left ..).trans p.2.le
  let v (p : Steps t) := st p.1.1 p.1.2
  let r (p : Steps t) := rest p.1.1 p.1.2
  let c (p : Steps t) := count p.1.1 p.1.2
  let m (p : Steps t) := n p.1.1
  let z (p : Steps t) := packWord (x p.1.1) (v p)
  have u : P m z (fun p => packWord (r p) (c p)) := P.input.snd
  have test (p : Steps t) : (r p).isEmpty = true ↔ (l p.1.1).length ≤ p.1.2 := by
    simp only [r,rest,List.isEmpty_iff_length_eq_zero]
    constructor
    · intro hz
      have y := many_lo f ((l p.1.1).drop p.1.2)
      rw [List.length_drop] at y
      omega
    · intro l'
      rw [List.drop_eq_nil_of_le l'];rfl
  apply P.branch u.fst.empty
  · refine (P.sub Subtype.val u).congr ?_
    intro p
    have le := (test p.1).mp p.2
    simp only [st,r,c,rest,count, List.drop_eq_nil_of_le le, min_eq_right le,
      List.drop_eq_nil_of_le (le.trans (Nat.le_succ _)),min_eq_right (le.trans (Nat.le_succ _))]
  · let D := {p : Steps t // (r p).isEmpty = false}
    have lt (p : D) : p.1.1.2 < (l p.1.1.1).length := lt_of_not_ge (by
      intro b;have := (test p.1).mpr b;rw [p.2] at this;contradiction)
    let a (p : D) := (l p.1.1.1)[p.1.1.2]'(lt p)
    have e (p : D) : r p.1 = true :: packWord (f (a p)) (rest p.1.1.1 (p.1.1.2+1)) := by
      unfold r rest
      rw [List.drop_eq_getElem_cons (lt p),many]
    have g := P.sub (fun p : D => p.1) u
    refine (((g.fst.congr e).tail.snd).pair (P.cons true g.snd)).congr ?_
    intro p
    have ht := lt p
    simp only [c,count,st,min_eq_left ht.le,min_eq_left (show p.1.1.2+1 ≤ _ from ht)]
    rfl

theorem flat_bound {l : List A} {d : ℕ} (h : ∀ a ∈ l, (g a).length ≤ d) :
    (l.flatMap g).length ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have u := ih (fun b hb => h b (by simp [hb]))
    have t := h a (by simp)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem flat_collect (v : I → ℕ → W) (hj : UN n x j)
    (h : P (fun p : Index j => n p.1.1) (fun p => packWord (x p.1.1) (unary p.1.2))
      (fun p => v p.1.1 p.1.2)) (hx : Sized n x) :
    P n x (fun i => (List.range (j i)).flatMap (v i)) := by
  let u (i : I) (k : ℕ) := (List.range k).flatMap (v i)
  refine P.iter u hj P.nil ?_ ?_ hx
  · obtain ⟨d,hd⟩ := h.size (size_index hj hx)
    have t : Bound n (fun i => (n i+2)^d) := ⟨d,fun _ => le_rfl⟩
    refine (((hj.bound hx).mul t).sub (fun p : Index j => p.1.1)).mono ?_
    intro p
    refine le_trans (flat_bound (g:=v p.1.1) (d:=(n p.1.1+2)^d) (l:=List.range p.1.2) ?_) ?_
    · intro k hk
      exact hd ⟨(p.1.1,k),(List.mem_range.mp hk).trans p.2⟩
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ p.2.le
  · let X (p : Index j) := packWord (x p.1.1) (packWord (unary p.1.2) (u p.1.1 p.1.2))
    have a : P (fun p : Index j => n p.1.1) X X := P.input
    have b := (a.fst.pair a.snd.fst).trans h
    exact (a.snd.snd.append b).congr (fun p => by simp [u,List.range_succ])

theorem PL.packable [Inhabited A] (hl : PL n x f l)
    (enc : ∀ {J : Type} {m : J → ℕ} {z : J → W} {v : J → A},
      P m z (fun i => f (v i)) → Sized m z → P m z (fun i => g (v i)))
    (hx : Sized n x) : P n x (fun i => pack g (l i)) := by
  let k (i : I) := (l i).length
  let v (i : I) (j : ℕ) := g ((l i).getD j default)
  have hj := hl.length hx
  have h : P (fun p : Index k => n p.1.1) (fun p => packWord (x p.1.1) (unary p.1.2))
      (fun p => v p.1.1 p.1.2) := by
    have s := size_index hj hx
    have r : P (fun p : Index k => n p.1.1) (fun p => packWord (x p.1.1) (unary p.1.2))
        (fun p => packWord (x p.1.1) (unary p.1.2)) := P.input
    have a := PL.get (r.fst.trans (hl.sub (fun p : Index k => p.1.1))) r.snd (fun p => p.2) s
    exact (enc a s).congr (fun p => by simp [v,List.getD,show _ < (l _).length from p.2])
  have e (i : I) : (List.range (k i)).flatMap (v i) = (l i).flatMap g := by
    have eq : (List.range (k i)).map (fun j => (l i).getD j default) = l i := by
      apply List.ext_getElem
      · simp [k]
      · intro j _ hj
        simp [List.getD,hj]
    exact (List.flatMap_map ..).symm.trans (congrArg (List.flatMap g) eq)
  exact (hj.append (P.cons false (flat_collect v hj h hx))).congr
    (fun i => by rw [e];simp [pack])

theorem asNumeral {a : I → ℕ} (h : BN n x a) (s : Sized n x) :
    P n x (fun i => numeral (a i)) := by
  refine ((h.repeat true s).append (P.cons false h)).congr ?_
  intro i
  have e (u : W) : u.flatMap (fun b => [b]) = u := by induction u <;> simp_all
  simp [numeral,pack,e]

theorem asRat {a : I → ℚ} (h : PQ n x a) (s : Sized n x) :
    P n x (fun i => ratBits (a i)) := by
  have u : BN n x (fun i => (a i).num.natAbs) := h.tail.fst
  have v : BN n x (fun i => (a i).den) := h.tail.snd
  exact h.head.append (asNumeral u s) |>.append (asNumeral v s)

def runCode (a : Bool × ℚ) := a.1 :: qword a.2

theorem asRun {a : I → Bool × ℚ} (h : P n x (fun i => runCode (a i))) (s : Sized n x) :
    P n x (fun i => (a i).1 :: ratBits (a i).2) :=
  h.head.push (asRat (a:=fun i => (a i).2) h.tail s)

theorem asRow {a : I → Row} (h : PL n x qword a) (s : Sized n x) :
    P n x (fun i => pack ratBits (a i)) :=
  h.packable (fun g sx => asRat g sx) s

theorem asBits {c : I → Certificate}
    (hs : PQ n x (fun i => (c i).speed))
    (hw : PL n x runCode (fun i => (c i).attack))
    (hr : PL n x (many qword) (fun i => (c i).rows))
    (s : Sized n x) : P n x (fun i => bits (c i)) := by
  have w := hw.packable (g:=fun a => a.1 :: ratBits a.2) (fun h sx => asRun h sx) s
  have r := hr.packable (g:=pack ratBits) (fun h sx => asRow h sx) s
  exact ((asRat hs s).append w).append r

end P004.Paper.Poly
