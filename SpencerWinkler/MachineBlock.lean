/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineStack

@[expose] public section

/-! Structured programs with four working stacks and one empty stack
    for unconditional jumps. A marker ends each packed word and protects
    all data below it across nested calls. -/
namespace P004.Paper.Machine.Blocks

inductive Reg where
  | a | b | c | d | jump
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.a,.b,.c,.d,.jump}, by intro r; cases r <;> simp⟩

abbrev X := Option Bool
abbrev Stack := List X

structure Frame where
  a : Stack
  b : Stack
  c : Stack
  d : Stack

def Frame.stacks (s : Frame) : Stacks Reg X
  | .a => s.a
  | .b => s.b
  | .c => s.c
  | .d => s.d
  | .jump => []

def Frame.put (s : Frame) (r : Reg) (w : Stack) : Frame :=
  match r with
  | .a => {s with a := w}
  | .b => {s with b := w}
  | .c => {s with c := w}
  | .d => {s with d := w}
  | .jump => s

def Frame.pop (s : Frame) (r : Reg) : Frame := s.put r (s.stacks r).tail
def Frame.top (s : Frame) (r : Reg) : X := (s.stacks r).head?.join
def Frame.add (s : Frame) (r : Reg) (x : X) : Frame := s.put r (x :: s.stacks r)

theorem pop_eq (s : Frame) (r : Reg) :
    Function.update s.stacks r (s.stacks r).tail = (s.pop r).stacks := by
  funext i
  cases r <;> cases i <;> rfl

theorem push_eq (s : Frame) {r : Reg} (h : r ≠ .jump) (x : X) :
    Function.update s.stacks r (x :: s.stacks r) = (s.add r x).stacks := by
  funext i
  cases r <;> cases i <;> first | rfl | contradiction

inductive Block where
  | skip
  | put (r : Reg) (x : X)
  | seq (a b : Block)
  | gate (r : Reg) (e y n : Block)
  | loop (r : Reg) (y n : Block)

infixr:65 " ;;ₛ " => Block.seq

def pick {α : Type} (e y n : α) : X → α
  | none => e
  | some true => y
  | some false => n

inductive Exec : Block → Frame → ℕ → Frame → Prop where
  | skip (x : Frame) : Exec .skip x 1 x
  | put (x : Frame) {r : Reg} (h : r ≠ .jump) (v : X) :
      Exec (.put r v) x 1 (x.add r v)
  | seq {a b x y z t u} : Exec a x t y → Exec b y u z → Exec (a ;;ₛ b) x (t+u) z
  | gate {r e y n x t z} :
      Exec (pick e y n (x.top r)) (x.pop r) t z → Exec (.gate r e y n) x (1+t) z
  | stop {r y n x} : x.top r = none → Exec (.loop r y n) x 1 (x.pop r)
  | again {r y n x v u t z b} : x.top r = some b →
      Exec (if b then y else n) (x.pop r) t v →
      Exec (.loop r y n) v u z → Exec (.loop r y n) x (1+t+u) z
  | mono {a x y t u} : Exec a x t y → t ≤ u → Exec a x u y

abbrev Line := Cmd Reg X ℕ

def Block.width : Block → ℕ
  | .skip | .put .. => 1
  | .seq a b => a.width + b.width
  | .gate _ e y n => 1 + e.width + y.width + n.width
  | .loop _ y n => 1 + y.width + n.width

def Block.asm : Block → ℕ → ℕ → List Line
  | .skip, _, k => [.pop .jump (fun _ => k)]
  | .put r v, _, k => [.push r v k]
  | .seq a b, s, k => a.asm s (s+a.width) ++ b.asm (s+a.width) k
  | .gate r e y n, s, k =>
    let i := s+1
    let j := i+e.width
    let l := j+y.width
    .pop r (fun o => pick i j l o.join) ::
      (e.asm i k ++ (y.asm j k ++ n.asm l k))
  | .loop r y n, s, k =>
    let i := s+1
    let j := i+y.width
    .pop r (fun o => pick k i j o.join) ::
      (y.asm i s ++ n.asm j s)

theorem Block.length_asm (a : Block) (s k : ℕ) : (a.asm s k).length = a.width := by
  induction a generalizing s k <;> simp_all [asm,width] <;> omega

variable {Q : Type} (p : Program Reg X Q) (pc : ℕ → Q)
def rename (pc : ℕ → Q) : Line → Cmd Reg X Q
  | .pop r k => .pop r (fun v => pc (k v))
  | .push r v k => .push r v (pc k)
  | .halt => .halt

def Fits (s : ℕ) (code : List Line) : Prop :=
  ∀ i : ℕ, ∀ a : Line, code[i]? = some a → p.op (pc (s+i)) = rename pc a

def Reach (s : ℕ) (x : Frame) (t k : ℕ) (y : Frame) : Prop :=
  ∃ u ≤ t, p.step^[u] (pc s,x.stacks) = (pc k,y.stacks)

variable {p pc} {a b : List Line} {s k : ℕ} {f : Line}

theorem Fits.head (h : Fits p pc s (f :: a)) : p.op (pc s) = rename pc f := h 0 f rfl

theorem Fits.tail (h : Fits p pc s (f :: a)) : Fits p pc (s+1) a := by
  intro i y hy
  rw [show s+1+i = s+(i+1) by omega]
  exact h (i+1) y hy

theorem Fits.left (h : Fits p pc s (a ++ b)) : Fits p pc s a := by
  intro i y hy
  exact h i y (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).choose]; exact hy)

theorem Fits.right (h : Fits p pc s (a ++ b)) : Fits p pc (s+a.length) b := by
  intro i y hy
  rw [Nat.add_assoc]
  exact h _ y (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hy)

theorem Fits.asm_right {d : Block} {j : ℕ} (h : Fits p pc s (d.asm s j ++ b)) :
    Fits p pc (s + d.width) b := by simpa [Block.length_asm] using h.right

theorem Reach.one {x y : Frame} (h : p.step (pc s,x.stacks) = (pc k,y.stacks)) :
    Reach p pc s x 1 k y := ⟨1, le_rfl, h⟩

theorem Reach.trans {x y z : Frame} {t u j : ℕ}
    (h : Reach p pc s x t k y) (g : Reach p pc k y u j z) :
    Reach p pc s x (t+u) j z := by
  obtain ⟨i,hi,e⟩ := h
  obtain ⟨l,hl,f⟩ := g
  exact ⟨l+i,by omega, by rw [Function.iterate_add_apply,e,f]⟩

theorem Reach.pop {r : Reg} {next : Option X → ℕ} {x : Frame}
    (h : p.op (pc s) = rename pc (.pop r next)) :
    Reach p pc s x 1 (next (x.stacks r).head?) (x.pop r) := by
  apply Reach.one
  simp only [Program.step, Program.run, h, rename, pop_eq]

theorem Exec.run {a : Block} {x y : Frame} {t : ℕ} (h : Exec a x t y) :
    ∀ {s k : ℕ}, Fits p pc s (a.asm s k) → Reach p pc s x t k y := by
  induction h with
  | skip x =>
    intro s k h
    rw [Block.asm] at h
    exact Reach.pop h.head
  | put x hr v =>
    intro s k h
    rw [Block.asm] at h
    apply Reach.one
    simp only [Program.step,Program.run,h.head,rename,push_eq x hr]
  | seq _ _ ia ib =>
    intro s k h
    rw [Block.asm] at h
    exact (ia h.left).trans (ib h.asm_right)
  | @gate r e y n x t z _ ih =>
    intro s k h
    rw [Block.asm] at h
    have g := Reach.pop (x := x) h.head
    apply g.trans
    apply ih
    change Fits p pc (pick _ _ _ (x.top r)) ((pick e y n (x.top r)).asm (pick _ _ _ (x.top r)) _)
    rcases x.top r with _|(_|_)
    · exact h.tail.left
    · exact h.tail.asm_right.asm_right
    · exact h.tail.asm_right.left
  | @stop r y n x hx =>
    intro s k h
    rw [Block.asm] at h
    have g := Reach.pop (x := x) h.head
    unfold Frame.top at hx
    simpa only [hx,pick] using g
  | @again r y n x v u t z d hx _ _ ih ig =>
    intro s k h
    have fin := ig h
    rw [Block.asm] at h
    have g := Reach.pop (x := x) h.head
    unfold Frame.top at hx
    simp only [hx,pick] at g
    apply Reach.trans _ fin
    apply g.trans
    apply ih
    cases d
    · exact h.tail.asm_right
    · exact h.tail.left
  | mono _ le ih =>
    intro s k h
    obtain ⟨j,hj,e⟩ := ih h
    exact ⟨j,hj.trans le,e⟩

def addr (c : Block) (i : ℕ) : Fin (c.width+1) := ⟨min i c.width, by omega⟩

def link (c : Block) : Program Reg X (Fin (c.width+1)) where
  io := .a
  read := some true
  write x := x.getD false
  start := addr c 0
  op q := rename (addr c) ((c.asm 0 c.width).getD q.val .halt)

theorem link_fits (c : Block) : Fits (link c) (addr c) 0 (c.asm 0 c.width) := by
  intro i f hf
  have lt := (List.getElem?_eq_some_iff.mp hf).choose
  rw [Block.length_asm] at lt
  simp [link,addr,min_eq_left lt.le,List.getD,hf]

theorem link_halt (c : Block) : (link c).op (addr c c.width) = .halt := by
  simp [link,addr,List.getD,List.getElem?_eq_none (by simp [Block.length_asm] :
    (c.asm 0 c.width).length ≤ c.width),rename]

theorem link_run {c : Block} {x y : Frame} {t : ℕ} (h : Exec c x t y) :
    (link c).step^[t] ((link c).start, x.stacks) = (addr c c.width, y.stacks) := by
  obtain ⟨u,hu,e⟩ := h.run (link_fits c)
  have fixed : (link c).step (addr c c.width,y.stacks) = (addr c c.width,y.stacks) := by
    simp only [Program.step,Program.run,link_halt]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [Nat.add_comm u j,Function.iterate_add_apply]
  change (link c).step^[j] ((link c).step^[u] (addr c 0, x.stacks)) = _
  rw [e, Function.iterate_fixed fixed]

end P004.Paper.Machine.Blocks
