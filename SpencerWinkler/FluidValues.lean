/-
Copyright 2026 Hoonseok Yoon
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpencerWinkler.FluidTables
public import SpencerWinkler.FluidHits

@[expose] public section

/-! Four complete real-path certificates, independent of the reduction.
Only the discrete threshold conjunct of Listed uses the reduction A. -/
namespace P004.Paper
namespace Fluid

def rationalPath : Bool → List ℕ → List (Bool × ℚ)
  | _, [] => []
  | b, n::ns => (b,n) :: rationalPath (!b) ns

theorem realize_path (b : Bool) (ds : List ℕ) :
    realize (rationalPath b ds) = alternating b ds := by
  induction ds generalizing b with
  | nil => rfl
  | cons n ns ih =>
    rw [rationalPath, alternating]
    simp only [realize, List.map_cons, Rat.cast_natCast]
    exact congrArg (List.cons (b,(n:ℝ))) (ih (!b))

def make (v : ℚ) (D : ℤ) (ds : List ℕ) (xs : Family) : Certificate :=
  ⟨v, rationalPath true ds, table D xs⟩

theorem checked_certifies {n L : ℕ} {D c : ℤ} {xs : Family} {ds : List ℕ} {v : ℚ}
    (hD : 0 < D) (hc : 0 < c) (hv : v = (c:ℚ)/D)
    (first : List.replicate L (0:ℤ) ++ [D] ∈ weights xs)
    (h : checked n D c xs) (g : confirms L D c ds) :
    Certifies L (make v D ds xs) := by
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  refine ⟨?_, ?_, ?_, checked_rows hD h v hv⟩
  · rw [show (make v D ds xs).speed = v by rfl, hv]
    exact div_pos (by exact_mod_cast hc) hd
  · change Hits L (v:ℝ) (realize (rationalPath true ds))
    rw [realize_path, hv, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact confirmed hD g
  change _ ∈ (weights xs).map (normRow D)
  refine List.mem_map.mpr ⟨_, first, ?_⟩
  simp [normRow, hd.ne']

theorem listed_of_cert {L : ℕ} {c : Certificate} {ds : List ℕ} {v p : ℝ}
    (ha : A) (hl : 1 ≤ L) (hc : Certifies L c) (hv : (c.speed:ℝ) = v)
    (hp : (1-v)/2 = p) (hr : c.rows.length = ds.length)
    (he : realize c.attack = alternating true ds) :
    Listed L v p ds := by
  subst v p
  exact ⟨cert_value hc, cert_threshold ha hl hc, he ▸ hc.2.1, c, hc, rfl, hr, he⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def cert1 := make (1/3) 6 [2,1] rows1
def cert2 := make (1/7) 28 [4,2,1] rows2
def cert3 := make (65/751) 384512 ten rows3
def cert4 := make (15751/255705) 67031531520 nineteen rows4

theorem certifies_one : Certifies 1 cert1 := by
  apply checked_certifies (by decide) (by decide) (by norm_num) _ checked1
  · decide +kernel
  · exact List.mem_cons_self

theorem certifies_two : Certifies 2 cert2 := by
  apply checked_certifies (by decide) (by decide) (by norm_num) _ checked2
  · decide +kernel
  · exact List.mem_cons_self

theorem certifies_three : Certifies 3 cert3 := by
  apply checked_certifies (by decide) (by decide) (by norm_num) _ checked3
  · decide +kernel
  · exact List.mem_cons_self

theorem certifies_four : Certifies 4 cert4 := by
  apply checked_certifies (by decide) (by decide) (by norm_num) _ checked4
  · decide +kernel
  · exact List.mem_cons_self

end Fluid
open Fluid

theorem fluid_one : Value 1 (1/3) := by
  simpa [cert1,make] using cert_value certifies_one

theorem fluid_two : Value 2 (1/7) := by
  simpa [cert2,make] using cert_value certifies_two

theorem fluid_three : Value 3 (65/751) := by
  simpa [cert3,make] using cert_value certifies_three

theorem fluid_four : Value 4 (15751/255705) := by
  simpa [cert4,make] using cert_value certifies_four

theorem listed_one (ha : A) : Listed 1 (1/3) (1/3) [2,1] :=
  listed_of_cert ha (by decide) certifies_one (by norm_num [cert1,make])
    (by norm_num) rfl (realize_path _ _)

theorem listed_two (ha : A) : Listed 2 (1/7) (3/7) [4,2,1] :=
  listed_of_cert ha (by decide) certifies_two (by norm_num [cert2,make])
    (by norm_num) rfl (realize_path _ _)

theorem listed_three (ha : A) : Listed 3 (65/751) (343/751) ten :=
  listed_of_cert ha (by decide) certifies_three (by norm_num [cert3,make])
    (by norm_num) rfl (realize_path _ _)

theorem listed_four (ha : A) : Listed 4 (15751/255705) (119977/255705) nineteen :=
  listed_of_cert ha (by decide) certifies_four (by norm_num [cert4,make])
    (by norm_num) rfl (realize_path _ _)

end P004.Paper
