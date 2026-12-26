/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineWord

@[expose] public section

/-! Compile the word algebra to structured finite-control stack code.
    Every code fragment works for all four scratch suffixes simultaneously.
    Bounds count individual push/pop instructions, including empty tests. -/
namespace P004.Paper.Machine.Blocks
open Poly

variable {I : Type} {n : I → ℕ} {x y z : I → W}

def Built (n : I → ℕ) (x y : I → W) : Prop :=
  ∃ c : Block, ∃ time : I → ℕ, Bound n time ∧
    ∀ i s, Exec c (main (x i) s) (time i) (main (y i) s)

theorem Built.thenDo (h : Built n x y) (g : Built n y z) : Built n x z := by
  obtain ⟨a,t,ht,ha⟩ := h
  obtain ⟨b,u,hu,hb⟩ := g
  exact ⟨a ;;ₛ b,_,ht.add hu,fun i s => (ha i s).seq (hb i s)⟩

theorem Built.after (h : Built n x y) {t : I → ℕ} (c : Block) (ht : Bound n t)
    (f : ∀ i s, Exec c (main (y i) s) (t i) (main (z i) s)) : Built n x z :=
  h.thenDo ⟨c,t,ht,f⟩

theorem Built.join {w : I → W} {t : I → ℕ}
    (hx : Sized n x) (h : Built n x y) (g : Built n x z)
    (c : Block) (ht : Bound n t)
    (f : ∀ i s, Exec c (main (y i) (main (z i) s)) (t i) (main (w i) s)) :
    Built n x w := by
  obtain ⟨a,v,hv,ha⟩ := h
  obtain ⟨b,u,hu,hb⟩ := g
  have p := (Bound.const 10).mul hx
  refine ⟨save ;;ₛ b ;;ₛ load ;;ₛ a ;;ₛ c,_,
    (p.add (Bound.const 5)).add (hu.add ((p.add (Bound.const 4)).add (hv.add ht))),?_⟩
  intro i s
  exact (save_spec (x i) s).seq ((hb i (saved (x i) s)).seq
    ((load_spec (x i) (main (z i) s)).seq ((ha i (main (z i) s)).seq (f i s))))

theorem Built.uniform (h : Built n x y) :
    ∃ c : Block, ∃ d : ℕ, ∀ i s,
      Exec c (main (x i) s) ((n i + 2)^d) (main (y i) s) := by
  obtain ⟨a,t,⟨d,hd⟩,h⟩ := h
  exact ⟨a,d,fun i s => (h i s).mono (hd i)⟩

theorem pow_bound (n : I → ℕ) (d : ℕ) : Bound n (fun i => (n i+2)^d) :=
  ⟨d,fun _ => le_rfl⟩

theorem Built.branch {b : I → Bool}
    (hx : Sized n x) (h : Built n x (fun i => [b i]))
    (y1 : Built (fun i : {i // b i = true} => n i.1) (fun i => x i.1) (fun i => y i.1))
    (y0 : Built (fun i : {i // b i = false} => n i.1) (fun i => x i.1) (fun i => y i.1)) :
    Built n x y := by
  obtain ⟨a,t,ht,ha⟩ := h
  obtain ⟨yes,d,hy⟩ := y1.uniform
  obtain ⟨no,e,hn⟩ := y0.uniform
  have p := (Bound.const 10).mul hx
  let use := fun a => flush .a ;;ₛ load ;;ₛ a
  refine ⟨save ;;ₛ a ;;ₛ Block.gate .a .skip (use yes) (use no),_,
    (p.add (Bound.const 5)).add (ht.add ((Bound.const 1).add ((Bound.const 1).add
      ((p.add (Bound.const 4)).add ((pow_bound n d).add (pow_bound n e)))))),?_⟩
  intro i s
  refine Exec.seq (save_spec (x i) s) (Exec.seq (ha i (saved (x i) s)) ?_)
  refine Exec.gate (t := 1+(10*(x i).length+4+((n i+2)^d+(n i+2)^e))) ?_
  dsimp only
  cases hi : b i with
  | true =>
    exact Exec.seq (flushA [] s.a s.b (word (x i) s.c) s.d) ((load_spec (x i) s).seq
      ((hy ⟨i,hi⟩ s).mono (Nat.le_add_right _ _)))
  | false =>
    exact Exec.seq (flushA [] s.a s.b (word (x i) s.c) s.d) ((load_spec (x i) s).seq
      ((hn ⟨i,hi⟩ s).mono (Nat.le_add_left _ _)))

def repeatBody (c : Block) := copy ;;ₛ pack ;;ₛ c
def repeatCode (c : Block) := Block.loop .d (repeatBody c) (repeatBody c)

theorem repeat_spec (c : Block) (u : ℕ → W) (x t : W) (k d : ℕ) (s : Frame)
    (h : ∀ j, k ≤ j → j < k+t.length → ∀ a,
      Exec c (main (packWord x (u j)) a) d (main (u (j+1)) a)) :
    Exec (repeatCode c) (main (u k) (count t (saved x s)))
      (t.length*(20*x.length+10+d)+1) (main (u (k+t.length)) (saved x s)) := by
  induction t generalizing k with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,Nat.add_zero]
    exact Exec.stop rfl
  | cons v t ih =>
    have g := ih (k+1) (fun j hj hj' => h j (by omega) (by simp; omega))
    have body : Exec (repeatBody c) (main (u k) (count t (saved x s)))
        ((10*x.length+5)+((10*x.length+4)+d)) (main (u (k+1)) (count t (saved x s))) :=
      (copy_spec x (main (u k) (count t s))).seq
        ((pack_spec x (u k) (count t (saved x s))).seq (h k le_rfl (by simp) _))
    rw [show k + (v :: t).length = k+1+t.length by simp; omega]
    refine Exec.mono (Exec.again (b:=v) (t:= (10*x.length+5)+((10*x.length+4)+d))
      rfl ?_ g) ?_
    · cases v <;> exact body
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega

theorem Built.loop {t : I → W} (u : I → ℕ → W)
    (hx : Sized n x) (ht : Sized n t)
    (a : Built n x t) (b : Built n x (fun i => u i 0))
    (f : Built (fun p : Steps t => n p.1.1)
      (fun p => packWord (x p.1.1) (u p.1.1 p.1.2))
      (fun p => u p.1.1 (p.1.2+1))) :
    Built n x (fun i => u i (t i).length) := by
  obtain ⟨ct,v,hv,gt⟩ := a
  obtain ⟨cz,w,hw,gz⟩ := b
  obtain ⟨c,d,g⟩ := f.uniform
  have copyCost := ((Bound.const 10).mul hx).add (Bound.const 5)
  have tallyCost := ((Bound.const 5).mul ht).add (Bound.const 2)
  have repeatCost := (ht.mul ((((Bound.const 20).mul hx).add
    (Bound.const 10)).add (pow_bound n d))).add (Bound.const 1)
  have clearCost := ((Bound.const 5).mul hx).add (Bound.const 1)
  refine ⟨save ;;ₛ ct ;;ₛ tally ;;ₛ copy ;;ₛ cz ;;ₛ repeatCode c ;;ₛ flush .c,_,
    copyCost.add (hv.add (tallyCost.add (copyCost.add (hw.add (repeatCost.add clearCost))))),?_⟩
  intro i s
  have rep := repeat_spec c (u i) (x i) (t i).reverse 0 ((n i+2)^d) s
    (fun j _ hj a => g ⟨(i,j), by simpa using hj⟩ a)
  rw [List.length_reverse,zero_add] at rep
  exact (save_spec (x i) s).seq ((gt i (saved (x i) s)).seq
    ((tally_spec (t i) (saved (x i) s)).seq
      ((copy_spec (x i) (count (t i).reverse s)).seq
        ((gz i (count (t i).reverse (saved (x i) s))).seq
          (rep.seq (flushC (x i) (word (u i (t i).length) s.a) s.b s.c s.d))))))

theorem build (h : P n x y) (hx : Sized n x) : Built n x y := by
  induction h with
  | input => exact ⟨.skip,_, Bound.const 1,fun _ _ => Exec.skip _⟩
  | @nil I n x =>
    exact ⟨remove,_,((Bound.const 5).mul hx).add (Bound.const 2),fun i => remove_spec (x i)⟩
  | cons b _ ih =>
    exact (ih hx).after (put .a (some b)) (Bound.const 1)
      (fun _ _ => Exec.put _ (by decide) _)
  | tail _ ih =>
    exact (ih hx).after dropOne (Bound.const 2) (fun _ => drop_spec _)
  | append f _ ih jh =>
    exact Built.join hx (ih hx) (jh hx) combine
      (((Bound.const 10).mul (f.size hx)).add (Bound.const 3))
      (fun _ => combine_spec _ _)
  | pair f _ ih jh =>
    exact Built.join hx (ih hx) (jh hx) pack
      (((Bound.const 10).mul (f.size hx)).add (Bound.const 4))
      (fun _ => pack_spec _ _)
  | @fst I n x y z f ih =>
    have hy := f.fst.size hx
    have hz := f.snd.size hx
    exact (ih hx).after takeFirst
      ((((Bound.const 8).mul hy).add ((Bound.const 5).mul hz)).add (Bound.const 7))
      (fun i => first_spec (y i) (z i))
  | @snd I n x y z f ih =>
    exact (ih hx).after takeSecond
      (((Bound.const 8).mul (f.fst.size hx)).add (Bound.const 5))
      (fun i => second_spec (y i) (z i))
  | branch _ _ _ ih jh kh =>
    exact Built.branch hx (ih hx) (jh (hx.sub Subtype.val)) (kh (hx.sub Subtype.val))
  | @empty I n x y f ih =>
    apply (ih hx).after (peek Option.isNone)
      (((Bound.const 5).mul (f.size hx)).add (Bound.const 4))
    intro i s
    have h := peek_spec (y i) Option.isNone s
    rw [show (y i).head?.isNone = (y i).isEmpty by cases y i <;> rfl] at h
    exact h
  | @head I n x y f ih =>
    apply (ih hx).after (peek (fun v => v.getD false))
      (((Bound.const 5).mul (f.size hx)).add (Bound.const 4))
    intro i s
    simpa using peek_spec (y i) (fun v => v.getD false) s
  | @loop I n x t u f _ hs _ ih jh kh =>
    have pair := Sized.pair (y:=fun p : Steps t => x p.1.1) (z:=fun p => u p.1.1 p.1.2)
      (hx.sub (fun p : Steps t => p.1.1)) hs
    exact Built.loop u hx (f.size hx) (ih hx) (jh hx) (kh pair)
  | trans f _ ih jh => exact (ih hx).thenDo (jh (f.size hx))

end P004.Paper.Machine.Blocks
