/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.FluidValues

@[expose] public section

/-! Equality cases. A maximizer follows the chain of strictly exposed
pivots backwards until only one positive injection can remain. -/
namespace P004.Paper.Fluid
noncomputable section
variable {w u : Path} {s t : ℝ} {b : Bool} {c : ℤ} {p q : Weights} {n k : ℕ}

def Ends (b : Bool) (w : Path) := ∃ (u : Path) (s : ℝ), w = u ++ [(b,s)]

theorem ends_of_nonempty (h : w ≠ []) : ∃ b, Ends b w := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w a _ => exact ⟨a.1, w, a.2, rfl⟩

theorem reduced_legal (h : Reduced w) : Legal w := fun a ha => (h.1 a ha).le

theorem reduced_prefix (h : Reduced (w ++ [(b,s)])) :
    Reduced w ∧ 0 < s ∧ (w ≠ [] → Ends (!b) w) := by
  have chain := List.isChain_append.mp h.2
  refine ⟨⟨fun x hx => h.1 x (by simp [hx]),chain.1⟩, h.1 (b,s) (by simp), ?_⟩
  intro hn
  obtain ⟨a,u,t,rfl⟩ := ends_of_nonempty hn
  have ne : a ≠ b := chain.2.2 (a,t) (by simp) (b,s) (by simp)
  have eq : (!b) = a := by cases a <;> cases b <;> simp_all
  exact ⟨u,t,by rw [eq]⟩

theorem snoc_scores (w : Path) (b : Bool) (s : ℝ) :
    scores (w ++ [(b,s)]) = step (scores w) b s := by simp [scores]

theorem snoc_time (w : Path) (b : Bool) (s : ℝ) :
    time (w ++ [(b,s)]) = time w + s := by simp [time]

def scale (a : ℝ) (w : Path) := w.map (fun x => (x.1, a*x.2))

theorem scale_scores {a : ℝ} (ha : 0 < a) (w : Path) :
    ∀ i, scores (scale a w) i = a * scores w i := by
  induction w using List.reverseRecOn with
  | nil => simp [scores,scale]
  | append_singleton w e ih =>
    obtain ⟨b,s⟩ := e
    have eq : scale a (w ++ [(b,s)]) = scale a w ++ [(b,a*s)] := by simp [scale]
    rw [eq, snoc_scores, snoc_scores]
    have fl (i : ℕ) : flow (scores (scale a w)) b (a*s) i =
        a * flow (scores w) b s i := by
      cases i with
      | zero => cases b <;> simp [flow]
      | succ i =>
        simp only [flow, ih]
        split
        · rw [mul_min_of_nonneg _ _ ha.le]
          congr 1; ring
        rw [mul_zero]
    intro i
    simp only [step, fl, ih, mul_add, mul_sub]

theorem scale_gap {a : ℝ} (ha : 0 < a) (w : Path) (i : ℕ) :
    gap (scores (scale a w)) i = a * gap (scores w) i := by
  rw [gap, gap, scale_scores ha, scale_scores ha]; ring

def Reached (c : ℤ) (p : Weights) (w : Path) :=
  prod (scores w) 0 p = c * time w

def Below (c : ℤ) (p : Weights) :=
  ∀ w, Legal w → prod (scores w) 0 p ≤ c * time w

theorem all_below {ps : List Weights} (cov : Covered c ps) :
    ∀ p ∈ ps, Below c p := by
  suffices h : ∀ w, Legal w → ∀ p ∈ ps, prod (scores w) 0 p ≤ c * time w from
    fun p hp w hw => h w hw p hp
  intro w hw
  induction w using List.reverseRecOn with
  | nil =>
    intro p hp
    clear hp
    have h : ∀ i, prod (scores []) i p = 0 := by
      induction p with
      | nil => intro; rfl
      | cons x p ih => intro i; rw [prod, ih]; simp [scores]
    rw [h]; simp [time]
  | append_singleton w e ih =>
    obtain ⟨b,s⟩ := e
    have pref : Legal w := fun x hx => hw x (by simp [hx])
    intro p hp
    obtain ⟨q,hq,le⟩ := cov p hp _ (ordered pref) b s (hw (b,s) (by simp))
    rw [snoc_scores, snoc_time]
    linarith only [le, ih pref q hq]

def Rigid (c : ℤ) (p : Weights) (b : Bool) :=
  ∀ w u, Reduced w → Reduced u → Ends b w → Ends b u →
    Reached c p w → Reached c p u → ∃ a : ℝ, 0 < a ∧ w = scale a u

theorem peel (hp : Below c p) (hq : Below c q) (test : link n c b p q k)
    (red : Reduced (w ++ [(b,s)])) (atp : Reached c p (w ++ [(b,s)])) :
    Reduced w ∧ Ends (!b) w ∧ Reached c q w ∧ s = gap (scores w) (offset b + 2*k) := by
  obtain ⟨rp,hs,ee⟩ := reduced_prefix red
  have leg := reduced_legal rp
  rw [Reached,snoc_scores,snoc_time] at atp
  obtain ⟨le,eq⟩ := link_bound (ordered leg) hs test (by linarith only [hp w leg, atp])
  have eq' : prod (step (scores w) b s) 0 p - c*s = prod (scores w) 0 q :=
    le_antisymm le (by linarith only [hq w leg, atp])
  have gap_eq := eq eq'
  have ne : w ≠ [] := by
    intro nil
    rw [nil] at gap_eq
    simp [gap,scores] at gap_eq
    exact hs.ne' gap_eq
  exact ⟨rp,ee ne,by unfold Reached; linarith only [eq',atp],gap_eq⟩

theorem rigid_link (hp : Below c p) (hq : Below c q) (test : link n c b p q k)
    (rigid : Rigid c q (!b)) : Rigid c p b := by
  rintro _ _ rw' ru ⟨w,s,rfl⟩ ⟨u,t,rfl⟩ hw hu
  obtain ⟨rw₀,ew,hw₀,hs⟩ := peel hp hq test rw' hw
  obtain ⟨ru₀,eu,hu₀,ht⟩ := peel hp hq test ru hu
  obtain ⟨a,ha,he⟩ := rigid w u rw₀ ru₀ ew eu hw₀ hu₀
  refine ⟨a,ha,?_⟩
  rw [hs,ht,he,scale_gap ha]
  simp [scale]

/-- At the terminal B the initial slope is zero, then every slope is
negative. Hence any positive attaining duration requires the second gap
to vanish beforehand. -/
def terminal (n : ℕ) (c : ℤ) (p : Weights) : Bool :=
  massOK (n+1) true p p && decide (root true p = c) &&
    down true (delta (tl p)) (diffs n (rest (tl p)))

theorem terminal_gap (test : terminal n c p) (hp : Below c p)
    (red : Reduced (w ++ [(true,s)])) (hit : Reached c p (w ++ [(true,s)])) :
    gap (scores w) 1 = 0 := by
  obtain ⟨rp,hs,_⟩ := reduced_prefix red
  have leg := reduced_legal rp
  have o := ordered leg
  rw [Reached,snoc_scores,snoc_time] at hit
  simp only [terminal, Bool.and_eq_true, decide_eq_true_eq] at test
  have le := (show 0 ≤ prod (step (scores w) true s) 0 p - c*s - prod (scores w) 0 p by
    linarith only [hp w leg,hit])
  rw [increment test.1.1,test.1.2,sub_self,diffs,gain_split o,Int.cast_zero,
    zero_mul,zero_add,zero_add] at le
  by_contra h
  have hu := lt_min hs (lt_of_le_of_ne (o 1).1 (Ne.symm h))
  exact ((down_sound o hu.le test.2 (i:=3)).2 rfl hu).not_ge le

theorem after_B (red : Reduced w) (en : Ends true w) :
    0 < gap (scores w) 0 := by
  obtain ⟨w,s,rfl⟩ := en
  obtain ⟨rp,hs,_⟩ := reduced_prefix red
  have o := ordered (reduced_legal rp)
  rw [snoc_scores]
  have hn := le_min hs.le (o 1).1
  have eq : gap (step (scores w) true s) 0 =
      gap (scores w) 0 + (s + min s (gap (scores w) 1))/2 := by
    norm_num [step, flow, gap]
    ring
  rw [eq]; linarith only [hs, hn, (o 0).1]

theorem after_BA (red : Reduced (w ++ [(false,s)])) (en : Ends true w) :
    0 < gap (scores (w ++ [(false,s)])) 1 := by
  obtain ⟨rp,hs,_⟩ := reduced_prefix red
  have o := ordered (reduced_legal rp)
  have hp := lt_min hs (after_B rp en)
  have hn := le_min hs.le (o 2).1
  rw [snoc_scores]
  have eq : gap (step (scores w) false s) 1 =
      gap (scores w) 1 + (min s (gap (scores w) 0) + min s (gap (scores w) 2))/2 := by
    norm_num [step, flow, gap]
    ring
  rw [eq]; linarith only [hp, hn, (o 1).1]



theorem terminal_singleton (test : terminal n c p) (hc : 0 < c)
    (hp : Below c p) (red : Reduced w) (en : Ends true w) (hit : Reached c p w) :
    ∃ s : ℝ, 0 < s ∧ w = [(true,s)] := by
  obtain ⟨w,s,rfl⟩ := en
  have hz := terminal_gap test hp red hit
  obtain ⟨rp,hs,prev⟩ := reduced_prefix red
  refine ⟨s,hs,?_⟩
  suffices w = [] by rw [this]; rfl
  by_contra h
  obtain ⟨u,t,rfl⟩ := prev h
  have hfalse : Reduced (u ++ [(false,t)]) := rp
  obtain ⟨_,ht,e⟩ := reduced_prefix hfalse
  by_cases ne : u ≠ []
  · exact (after_BA hfalse (e ne)).ne hz.symm
  have eq : u = [] := not_ne_iff.mp ne
  subst u
  have init : scores ([] ++ [(!true,t)]) = scores [] := by
    have hf (j : ℕ) : flow (scores []) (!true) t j = 0 := by
      cases j with
      | zero => rfl
      | succ j => simp [flow,scores,min_eq_right ht.le]
    ext i
    rw [snoc_scores, step, hf, hf, add_zero, sub_zero]
  have one := hp ([] ++ [(true,s)]) (by simp [Legal,hs.le])
  rw [Reached,snoc_scores,init,snoc_time,snoc_time] at hit
  rw [snoc_scores,snoc_time] at one
  have hp' : 0 < (c:ℝ) := by exact_mod_cast hc
  linarith only [one,hit,mul_pos hp' ht]

theorem rigid_terminal (test : terminal n c p) (hc : 0 < c)
    (hp : Below c p) : Rigid c p true := by
  intro w u rw' ru ew eu hw hu
  obtain ⟨s,hs,rfl⟩ := terminal_singleton test hc hp rw' ew hw
  obtain ⟨t,ht,rfl⟩ := terminal_singleton test hc hp ru eu hu
  exact ⟨s/t, div_pos hs ht, by simp [scale, div_mul_cancel₀ _ ht.ne']⟩

/-- The alternating equality chain starts with the letter at the end
of the completed path. It must reach the terminal row on B. -/
def rigidCheck (n : ℕ) (c : ℤ) : Bool → Weights → ℕ → Family → Bool
  | b,p,_,[] => b && terminal n c p
  | b,p,k,(q,j)::xs => link n c b p q k && rigidCheck n c (!b) q j xs

theorem checked_rigid {xs : Family} (hc : 0 < c)
    (under : ∀ r ∈ weights ((p,k)::xs), Below c r)
    (test : rigidCheck n c b p k xs) : Rigid c p b := by
  induction xs generalizing p k b with
  | nil =>
    simp only [rigidCheck,Bool.and_eq_true] at test
    rw [test.1]
    exact rigid_terminal test.2 hc (under _ List.mem_cons_self)
  | cons a xs ih =>
    obtain ⟨q,j⟩ := a
    simp only [rigidCheck,Bool.and_eq_true] at test
    have tail : ∀ r ∈ weights ((q,j)::xs), Below c r :=
      fun r hr => under _ (List.mem_cons_of_mem _ hr)
    exact rigid_link (under _ List.mem_cons_self) (tail _ List.mem_cons_self)
      test.1 (ih tail test.2)

/-- The first row is the target. The other last letter strictly loses. -/
def lost (n : ℕ) (c : ℤ) (b : Bool) (p : Weights) : Bool :=
  massOK n b p p && down true (root b p-c) (diffs n (skip b p))

theorem final_letter (test : lost n c (!b) p) (hp : Below c p)
    (red : Reduced w) (nonempty : w ≠ []) (hit : Reached c p w) : Ends b w := by
  obtain ⟨a,u,s,rfl⟩ := ends_of_nonempty nonempty
  by_cases h : a = b
  · exact ⟨u,s, by rw [h]⟩
  have eq : a = !b := by cases a <;> cases b <;> simp_all
  subst a
  obtain ⟨rp,hs,_⟩ := reduced_prefix red
  have leg := reduced_legal rp
  simp only [lost,Bool.and_eq_true] at test
  obtain ⟨_,lt⟩ := down_sound (ordered leg) hs.le test.2 (i:=offset (!b))
  have bad := lt rfl hs
  rw [← increment test.1] at bad
  rw [Reached,snoc_time,snoc_scores] at hit
  linarith only [bad,hit,hp u leg]

theorem initial_eq {D : ℤ} {L : ℕ} {v : ℝ} (hD : 0 < D) (hv : v = c/(D:ℝ))
    (hit : Hits L v w) :
    Reached c (List.replicate L (0:ℤ) ++ [D]) w := by
  have hq : (0:ℚ) < D := by exact_mod_cast hD
  have he : normRow D (List.replicate L 0 ++ [D]) = List.replicate L 0 ++ [1] := by
    simp [normRow, hq.ne']
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have eq := norm_dot D (List.replicate L 0 ++ [D]) (scores w)
  rw [he,target_row,hit.2.2,hv,div_mul_eq_mul_div] at eq
  exact (div_left_inj' hd.ne').mp eq.symm

theorem rigid_proof {D : ℤ} {L : ℕ} {v : ℝ} {xs : Family} {ds : List ℕ}
    (hD : 0 < D) (hc : 0 < c) (hv : v = c/(D:ℝ))
    (hp : p = List.replicate L (0:ℤ) ++ [D])
    (check : checked n D c ((p,k)::xs))
    (test : rigidCheck n c b p k xs)
    (forbid : lost n c (!b) p)
    (hred : Reduced (alternating true ds)) (hit : Hits L v (alternating true ds)) :
    UniqueShape L v ds := by
  have under := all_below (checked_sound check).2
  have compare := checked_rigid hc under test
  have goal : ∀ u, Reduced u → Hits L v u → Ends b u ∧ Reached c p u := by
    intro u red hu
    have reach : Reached c p u := by rw [hp]; exact initial_eq hD hv hu
    have ne : u ≠ [] := by
      intro nil
      have htime := hu.2.1
      simp [nil,time] at htime
    exact ⟨final_letter forbid (under _ List.mem_cons_self) red ne reach, reach⟩
  intro w rw' hw
  obtain ⟨ew,hw'⟩ := goal w rw' hw
  obtain ⟨eu,hu'⟩ := goal _ hred hit
  exact compare _ _ rw' hred ew eu hw' hu'

end
end P004.Paper.Fluid
