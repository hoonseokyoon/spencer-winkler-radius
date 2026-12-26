/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.MachineBlock
public import SpencerWinkler.WordPoly

@[expose] public section

/-! Stack primitives for binary words. Scratch-stack suffixes are arbitrary
    and are restored on return. Thus all blocks can be nested, including
    inside a loop whose counter already occupies the fourth stack. -/
namespace P004.Paper.Machine.Blocks
open Poly

abbrev put := Block.put
def each (r : Reg) (f : Bool → Block) := Block.loop r (f true) (f false)

theorem each_cons {r : Reg} {x y z : Frame} {f : Bool → Block}
    {t u : ℕ} {b : Bool} (hx : x.top r = some b) (h : Exec (f b) (x.pop r) t y)
    (g : Exec (each r f) y u z) : Exec (each r f) x (1+t+u) z := by
  apply Exec.again hx _ g
  cases b <;> exact h

def data (w : W) (a : Stack) := w.map some ++ a
def word (w : W) (a : Stack) := data w (none :: a)
def main (w : W) (s : Frame) : Frame := ⟨word w s.a, s.b,s.c,s.d⟩
def saved (w : W) (s : Frame) : Frame := ⟨s.a,s.b,word w s.c,s.d⟩
def count (w : W) (s : Frame) : Frame := ⟨s.a,s.b,s.c,word w s.d⟩

theorem sweep (F : W → W → Frame) (Z : W → Frame)
    (r : Reg) (f : Bool → Block)
    (h0 : ∀ y, (F [] y).top r = none)
    (hz : ∀ y, (F [] y).pop r = Z y)
    (ht : ∀ b x y, (F (b::x) y).top r = some b)
    (h : ∀ b x y, Exec (f b) ((F (b::x) y).pop r) 4 (F x (b::y)))
    (w : W) : Exec (each r f) (F w []) (5*w.length+1) (Z w.reverse) := by
  suffices g : ∀ y, Exec (each r f) (F w y) (5*w.length+1) (Z (w.reverse ++ y)) by
    simpa using g []
  induction w with
  | nil =>
    intro y
    rw [List.reverse_nil, List.nil_append, ← hz y]
    exact Exec.stop (h0 y)
  | cons b w ih =>
    intro y
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (each_cons (ht b w y) (h b w y) (ih (b::y))).mono (by simp; omega)

def flush (r : Reg) := each r (fun _ => .skip)
def moveTo (r u : Reg) := each r (fun b => put u (some b))
def fork := each .b (fun b => put .a (some b) ;;ₛ put .c (some b))

variable (w : W) (a b c d : Stack)

theorem ab :
    Exec (moveTo .a .b) ⟨word w a,b,c,d⟩ (5*w.length+1) ⟨a,data w.reverse b,c,d⟩ :=
  sweep (fun x y => ⟨word x a,data y b,c,d⟩) (fun y => ⟨a,data y b,c,d⟩)
    .a (fun v => put .b (some v)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => (Exec.put _ (by decide) _).mono (by decide)) w

theorem bootAB :
    Exec (moveTo .a .b) ⟨data w [],b,c,d⟩ (5*w.length+1) ⟨[],data w.reverse b,c,d⟩ :=
  sweep (fun x y => ⟨data x [],data y b,c,d⟩) (fun y => ⟨[],data y b,c,d⟩)
    .a (fun v => put .b (some v)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => (Exec.put _ (by decide) _).mono (by decide)) w

theorem ba :
    Exec (moveTo .b .a) ⟨a,word w b,c,d⟩ (5*w.length+1) ⟨data w.reverse a,b,c,d⟩ :=
  sweep (fun x y => ⟨data y a,word x b,c,d⟩) (fun y => ⟨data y a,b,c,d⟩)
    .b (fun v => put .a (some v)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => (Exec.put _ (by decide) _).mono (by decide)) w

theorem cb :
    Exec (moveTo .c .b) ⟨a,b,word w c,d⟩ (5*w.length+1) ⟨a,data w.reverse b,c,d⟩ :=
  sweep (fun x y => ⟨a,data y b,word x c,d⟩) (fun y => ⟨a,data y b,c,d⟩)
    .c (fun v => put .b (some v)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => (Exec.put _ (by decide) _).mono (by decide)) w

theorem ad :
    Exec (moveTo .a .d) ⟨word w a,b,c,d⟩ (5*w.length+1) ⟨a,b,c,data w.reverse d⟩ :=
  sweep (fun x y => ⟨word x a,b,c,data y d⟩) (fun y => ⟨a,b,c,data y d⟩)
    .a (fun v => put .d (some v)) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => (Exec.put _ (by decide) _).mono (by decide)) w

theorem fork_spec :
    Exec fork ⟨a,word w b,c,d⟩ (5*w.length+1)
      ⟨data w.reverse a,b,data w.reverse c,d⟩ :=
  sweep (fun x y => ⟨data y a,word x b,data y c,d⟩)
    (fun y => ⟨data y a,b,data y c,d⟩)
    .b (fun v => put .a (some v) ;;ₛ put .c (some v))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => ((Exec.put _ (by decide) _).seq
      (Exec.put _ (by decide) _)).mono (by decide)) w

theorem flushA :
    Exec (flush .a) ⟨word w a,b,c,d⟩ (5*w.length+1) ⟨a,b,c,d⟩ :=
  sweep (fun x _ => ⟨word x a,b,c,d⟩) (fun _ => ⟨a,b,c,d⟩)
    .a (fun _ => .skip) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => (Exec.skip _).mono (by decide)) w

theorem flushC :
    Exec (flush .c) ⟨a,b,word w c,d⟩ (5*w.length+1) ⟨a,b,c,d⟩ :=
  sweep (fun x _ => ⟨a,b,word x c,d⟩) (fun _ => ⟨a,b,c,d⟩)
    .c (fun _ => .skip) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => (Exec.skip _).mono (by decide)) w

def save := put .b none ;;ₛ moveTo .a .b ;;ₛ put .a none ;;ₛ put .c none ;;ₛ fork
def load := put .b none ;;ₛ moveTo .c .b ;;ₛ put .a none ;;ₛ moveTo .b .a
def copy := put .b none ;;ₛ moveTo .c .b ;;ₛ put .a none ;;ₛ put .c none ;;ₛ fork
def tally := put .d none ;;ₛ moveTo .a .d
def init := put .b none ;;ₛ moveTo .a .b ;;ₛ put .a none ;;ₛ moveTo .b .a
def strip := put .b none ;;ₛ moveTo .a .b ;;ₛ moveTo .b .a

theorem save_spec (s : Frame) :
    Exec save (main w s) (10*w.length+5) (main w (saved w s)) := by
  have g := fork_spec w.reverse (none::s.a) s.b (none::s.c) s.d
  rw [List.reverse_reverse,List.length_reverse] at g
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _) (Exec.seq
    (ab w s.a (none::s.b) s.c s.d) (Exec.seq (Exec.put _ (by decide) _)
     (Exec.seq (Exec.put _ (by decide) _) g)))) ?_
  omega

theorem load_spec (s : Frame) :
    Exec load (saved w s) (10*w.length+4) (main w s) := by
  have g := ba w.reverse (none::s.a) s.b s.c s.d
  rw [List.reverse_reverse,List.length_reverse] at g
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _)
    (Exec.seq (cb w s.a (none::s.b) s.c s.d) (Exec.seq (Exec.put _ (by decide) _) g))) ?_
  omega

theorem copy_spec (s : Frame) :
    Exec copy (saved w s) (10*w.length+5) (main w (saved w s)) := by
  have g := fork_spec w.reverse (none::s.a) s.b (none::s.c) s.d
  rw [List.reverse_reverse,List.length_reverse] at g
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _) (Exec.seq
    (cb w s.a (none::s.b) s.c s.d) (Exec.seq (Exec.put _ (by decide) _)
     (Exec.seq (Exec.put _ (by decide) _) g)))) ?_
  omega

theorem tally_spec (s : Frame) :
    Exec tally (main w s) (5*w.length+2) (count w.reverse s) := by
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _)
    (ad w s.a s.b s.c (none::s.d))) ?_
  omega

theorem init_spec :
    Exec init ⟨data w [],[],[],[]⟩ (10*w.length+4) ⟨word w [],[],[],[]⟩ := by
  have g := ba w.reverse [none] [] [] []
  rw [List.reverse_reverse,List.length_reverse] at g
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _)
    (Exec.seq (bootAB w [none] [] []) (Exec.seq (Exec.put _ (by decide) _) g))) ?_
  omega

theorem strip_spec :
    Exec strip ⟨word w [],[],[],[]⟩ (10*w.length+3) ⟨data w [],[],[],[]⟩ := by
  have g := ba w.reverse [] [] [] []
  rw [List.reverse_reverse,List.length_reverse] at g
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _)
    (Exec.seq (ab w [] [none] [] []) g)) ?_
  omega

def combine := put .b none ;;ₛ moveTo .a .b ;;ₛ moveTo .b .a
def tagged := each .b (fun v => put .a (some v) ;;ₛ put .a (some true))
def pack := put .b none ;;ₛ moveTo .a .b ;;ₛ put .a (some false) ;;ₛ tagged

def tag (x : W) := x.flatMap (fun v => [true,v])

theorem tagged_spec :
    Exec tagged ⟨a,word w b,c,d⟩ (5*w.length+1) ⟨data (tag w.reverse) a,b,c,d⟩ :=
  sweep (fun x y => ⟨data (tag y) a,word x b,c,d⟩)
    (fun y => ⟨data (tag y) a,b,c,d⟩)
    .b (fun v => put .a (some v) ;;ₛ put .a (some true))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => ((Exec.put _ (by decide) _).seq
      (Exec.put _ (by decide) _)).mono (by decide)) w

theorem combine_spec (y : W) (s : Frame) :
    Exec combine (main w (main y s)) (10*w.length+3) (main (w ++ y) s) := by
  have g := ba w.reverse (word y s.a) s.b s.c s.d
  rw [List.reverse_reverse,List.length_reverse,
    show data w (word y s.a) = word (w ++ y) s.a by simp [data,word]] at g
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _)
    (Exec.seq (ab w (word y s.a) (none::s.b) s.c s.d) g)) ?_
  omega

theorem pack_spec (y : W) (s : Frame) :
    Exec pack (main w (main y s)) (10*w.length+4) (main (packWord w y) s) := by
  have g := tagged_spec w.reverse (some false::word y s.a) s.b s.c s.d
  rw [List.reverse_reverse,List.length_reverse,
    show data (tag w) (some false::word y s.a) = word (packWord w y) s.a by
      simp [data,word,packWord,tag]] at g
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _)
    (Exec.seq (ab w (word y s.a) (none::s.b) s.c s.d)
      (Exec.seq (Exec.put _ (by decide) _) g))) ?_
  omega

/-- The false separator is turned into a loop-terminating marker.
    Payload bits are removed by the gate, not the loop test. -/
def scanFirst := Block.loop .a
  (.gate .a .skip (put .b (some true)) (put .b (some false))) (put .a none)
def takeFirst := put .b none ;;ₛ scanFirst ;;ₛ flush .a ;;ₛ put .a none ;;ₛ moveTo .b .a
def takeSecond := put .b none ;;ₛ scanFirst ;;ₛ flush .b

theorem scan_spec (y : W) :
    Exec scanFirst ⟨word (packWord w y) a,b,c,d⟩ (3*w.length+3)
      ⟨word y a,data w.reverse b,c,d⟩ := by
  induction w generalizing b with
  | nil =>
    exact Exec.again (b:=false) rfl (Exec.put _ (by decide) _) (Exec.stop rfl)
  | cons v w ih =>
    have g := ih (some v::b)
    rw [show data w.reverse (some v::b) = data (v::w).reverse b by simp [data]] at g
    refine Exec.mono (Exec.again (b := true) rfl (Exec.gate (t := 1) ?_) g) ?_
    · cases v <;> exact Exec.put _ (by decide) _
    · simp; omega

theorem flushB :
    Exec (flush .b) ⟨a,word w b,c,d⟩ (5*w.length+1) ⟨a,b,c,d⟩ :=
  sweep (fun x _ => ⟨a,word x b,c,d⟩) (fun _ => ⟨a,b,c,d⟩)
    .b (fun _ => .skip) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => (Exec.skip _).mono (by decide)) w

theorem first_spec (y : W) (s : Frame) :
    Exec takeFirst (main (packWord w y) s) (8*w.length+5*y.length+7) (main w s) := by
  have g := ba w.reverse (none::s.a) s.b s.c s.d
  rw [List.reverse_reverse,List.length_reverse] at g
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _)
    (Exec.seq (scan_spec w s.a (none::s.b) s.c s.d y)
      (Exec.seq (flushA y _ _ _ _) (Exec.seq (Exec.put _ (by decide) _) g)))) ?_
  omega

theorem second_spec (y : W) (s : Frame) :
    Exec takeSecond (main (packWord w y) s) (8*w.length+5) (main y s) := by
  refine Exec.mono (Exec.seq (Exec.put _ (by decide) _)
    (Exec.seq (scan_spec w s.a (none::s.b) s.c s.d y)
      (flushB w.reverse _ _ _ _))) ?_
  rw [List.length_reverse]
  omega

def dropOne := Block.gate .a (put .a none) .skip .skip

theorem drop_spec (s : Frame) : Exec dropOne (main w s) 2 (main w.tail s) := by
  cases w with
  | nil =>
    refine Exec.gate (t := 1) ?_
    exact Exec.put _ (r := .a) (by decide) none
  | cons v w =>
    refine Exec.gate (t := 1) ?_
    cases v <;> exact Exec.skip _

def single (v : Bool) := put .a none ;;ₛ put .a (some v)
def peek (f : X → Bool) := Block.gate .a (single (f none))
    (flush .a ;;ₛ single (f (some true))) (flush .a ;;ₛ single (f (some false)))

theorem single_spec (v : Bool) (s : Frame) : Exec (single v) s 2 (main [v] s) :=
  Exec.seq (Exec.put _ (by decide) _) (Exec.put _ (by decide) _)

theorem peek_spec (f : X → Bool) (s : Frame) :
    Exec (peek f) (main w s) (5*w.length+4) (main [f w.head?] s) := by
  cases w with
  | nil =>
    refine Exec.mono (Exec.gate (t := 2) ?_) (by decide)
    exact single_spec (f none) s
  | cons v w =>
    have h := (flushA w s.a s.b s.c s.d).seq (single_spec (f (some v)) s)
    refine Exec.mono (Exec.gate (t := 5*w.length+1+2) ?_) (by simp; omega)
    cases v <;> exact h

def remove := flush .a ;;ₛ put .a none

theorem remove_spec (s : Frame) :
    Exec remove (main w s) (5*w.length+2) (main [] s) := by
  exact (flushA w s.a s.b s.c s.d).seq (Exec.put _ (by decide) _)

end P004.Paper.Machine.Blocks
