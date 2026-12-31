module
public import Kernel94
public import Local93
public import Events92

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real Finset Penalty87 Tables92

variable {V C : Type*} [Fintype C] [DecidableEq C]
    {G : Network V} {x y : V} {R : Finset V}

theorem update_candidates (s : V → C) (blank i : C) (hy : y ∈ G.nb x)
    (hr : y ∉ R) :
    candidates G (Function.update s y i) blank R x =
    (candidates G s blank (insert y R) x).erase i := by
  have hx : x ≠ y := by rintro rfl; exact G.loopless _ hy
  have he : required (Function.update s y i) blank x = required s blank x := by
    simp [required,Function.update_of_ne hx]
  ext j
  simp only [candidates,mem_filter,mem_erase,he,mem_insert,not_or]
  constructor
  · rintro ⟨hj,ha⟩
    have hn := ha y hy hr
    rw [Function.update_self] at hn
    refine ⟨Ne.symm hn,hj,?_⟩
    intro z hz hz'
    have hs := ha z hz hz'.2
    rwa [Function.update_of_ne hz'.1] at hs
  · rintro ⟨hj,ht,ha⟩
    refine ⟨ht,?_⟩
    intro z hz hzr
    by_cases hzy : z = y
    · subst z
      rw [Function.update_self]
      exact Ne.symm hj
    · rw [Function.update_of_ne hzy]
      exact ha z hz ⟨hzy,hzr⟩

theorem empty_test (G : Network V) (s : V → C) (blank : C) (x : V) :
    (candidates G s blank ∅ x).card = missing G s blank x := by
  unfold candidates missing
  congr 1
  ext i
  simp [neighbourCount,card_eq_zero,eq_empty_iff_forall_notMem]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.update_candidates
#print axioms PaperB.Redraw93.empty_test
