module
public import Frame45
public import Gamma45

@[expose] public section

/-! All five graph predictions and their recursive tests. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Cutoff45 Forecast45 Shape45 Geometry45 Frame45

namespace Rec45
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {ℓ K : ℝ}

def pred (L : V → Finset C) (ℓ : ℝ) (x : V) (s : LState G L) (n : ℕ) (u : V × V) : Prop :=
  if h : n-1 < 4 then Pass L ℓ (S G u.1 u.2 x) s u.1 ⟨n-1,h⟩
  else EndPass L ℓ (S G u.1 u.2 x) s u.1

def setup (H : Frame G L ℓ K) (x : V) :
    Boundary44.Setup (LState G L) V (V × V) where
  N := G.nb
  T0 := Frame45.short L ℓ
  D0 := Size45.D ℓ
  D0_pos := lt_of_lt_of_le (by decide : 0 < 16) (Size45.lower H.min)
  vtx := Prod.fst
  C := Cdir G x
  child_nbr := by
    intro u j hj
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    exact I_mem G hy
  child_inj := by
    intro u j hj k hk e
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hk
    exact congrArg (fun a => (a,u.1)) e
  R := pred L ℓ x
  base := fun s u h => Frame45.base H s u.1 u.2 x h

lemma next_pass (s : LState G L) (x : V) (u : V × V) (j : Fin 4)
    (hf : forecast L ℓ (S G u.1 u.2 x) s u.1 j.succ) :
    pred L ℓ x s (j.val+2) u := by
  fin_cases j
  · exact hf.1 1 rfl
  · exact hf.1 2 rfl
  · exact hf.1 3 rfl
  · exact hf.2 rfl

lemma prev (s : LState G L) (x : V) (u : V × V) (j : Fin 4) :
    pred L ℓ x s (j.val+2-1) u = Pass L ℓ (S G u.1 u.2 x) s u.1 j := by
  fin_cases j <;> rfl

variable (H : Frame G L ℓ K) (x : V)

theorem tests (j : Fin 4) (u : V × V) (s : LState G L) :
    (experiment L (U G u.1 u.2 x) (lim ℓ)).hit (fun t =>
       (setup H x).toLevels.E t (j.val+2) u) s ≤ exp (-(exp ℓ / ℓ^10)) := by
  let w : ℝ := ((j.val+2 : ℕ) : ℝ) * (2 * (Size45.D ℓ : ℝ))
  have hw : w ≤ 5 * (2 * (Size45.D ℓ : ℝ)) := by
    have hj : ((j.val+2 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : j.val+2 ≤ 5)
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  have hcost : ((univ \ L u.1).card : ℝ) + ((G.nb u.1 \ I G u.1 u.2 x).card : ℝ) + w +
      exp ℓ / ℓ^3 ≤ Size45.k ℓ := by
    have hm : ((G.nb u.1 \ I G u.1 u.2 x).card : ℝ) ≤ 4 := by
      exact_mod_cast (cost_unicyclic G u.1 u.2 x (H.ball u.1)).1
    linarith [Size45.cost H.min, H.bans u.1]
  have rare := Fibre45.rare j (H.window j.succ) u.1 u.2 x s w (H.deg u.1) hcost
  refine le_trans (hit_mono _ ?_ s) rare
  rintro t ⟨hc,hf⟩
  refine ⟨?_,fun h => hf (next_pass t x u j h)⟩
  change (((Cdir G x u).filter (fun z => ¬ pred L ℓ x t (j.val+2-1) z)).card : ℝ) ≤ w at hc
  rw [Geometry45.count] at hc
  simp only [prev] at hc
  exact hc

def centreDraw (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x z : V) :
    Option (Fin 4 × V × V) → Rare44.Experiment (LState G L)
  | none => experiment L (U G z z x) (lim ℓ)
  | some (_,u) => experiment L (U G u.1 u.2 x) (lim ℓ)

theorem centre_hit (z : V) (a : Option (Fin 4 × V × V)) (s : LState G L) :
    (centreDraw G L ℓ x z a).hit (fun t =>
     (setup H x).toLevels.centreEv 4 t (setup H x).short
       (⌈((setup H x).D0 : ℝ) / 4⌉₊ : ℝ) (z,z) a) s ≤ exp (-(exp ℓ / ℓ^10)) := by
  rcases a with _ | ⟨j,u⟩
  · have h := Gamma45.centre L ℓ x (z,z) _ s H.min (H.deg z) (Size45.ceil H.min)
      (setup H x).toLevels (setup H x).short rfl (fun _ _ _ h => h) (fun _ _ _ h => h)
    rw [Gamma45.sites_eq] at h
    exact h
  · fin_cases j
    · exact tests H x 3 u s
    · exact tests H x 2 u s
    · exact tests H x 1 u s
    · exact tests H x 0 u s

end Rec45
#print axioms Rec45.setup
#print axioms Rec45.tests
#print axioms Rec45.centre_hit
