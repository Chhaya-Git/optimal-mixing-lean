module
public import Aggregate56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

variable {E D : Finset V}
variable {F : Space i t → V → ℝ}

theorem matching {N : Network V} (hb : 0 < b) (hs : Supported F) (g : Clean G N)
    (hl : ∀ v, Star53.act b t v ≤ L) (hl' : L ≤ 1/4) :
    (data F b).Match (Star53.act b t) N (mass b i t) L := by
  refine ⟨fun j => (pos hb j).le,fun x => rate_pos hb _ _,hl,chance hb,?_,
    consistent hb hs g hl hl',projection N hb F,rows hb hs g⟩
  intro j x y _ a
  change ¬ available i t j.val x at a
  simp [data,err,A,a,hs j x a]

variable [Fintype C]
lemma actual (f : LState G S → ℝ) (u b : ℝ) (i : C) (t : LState G S) :
    Supported (value f u b i t) :=
  fun j _ h => supported f u b j.property h

theorem matched {N : Network V} (f : LState G S → ℝ) (u : ℝ) (i : C) (t : LState G S)
    (hb : 0 < b) (g : Clean G N) (hl : ∀ v, Star53.act b t v ≤ L) (hl' : L ≤ 1/4) :
    (data (value f u b i t) b).Match (Star53.act b t) N (mass b i t) L :=
  matching hb (actual f u b i t) g hl hl'

#print axioms Local56.matched

end Local56
