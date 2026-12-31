module
public import Move65

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Stable65
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Rows63 Pale61 Cut62
variable {a w u r ℓ m C₀ P R t j : ℝ}

/-- Restore all edges incident with a pin. -/
def fill (G N : Network V) (X : Finset V) : Network V where
  nb x := (G.nb x).filter fun y => y ∈ N.nb x ∨ x ∈ X ∨ y ∈ X
  loopless x hx := G.loopless x (mem_filter.mp hx).1
  sym x y := by simp only [mem_filter,G.sym x y,N.sym x y]; tauto

omit [Fintype V] in
theorem filled (g : Directed (cut G X) N D h) : Directed G (fill G N X) D h := by
  refine ⟨fun x y h => ((mem_cut _).mp (g.sub x h)).2.2,g.cap,fun _ => filter_subset _ _,?_⟩
  intro x y hy
  by_cases c : x ∉ X ∧ y ∉ X
  · simpa [fill,c.1,c.2,hy] using g.cover x y ((mem_cut _).mpr ⟨c.1,c.2,hy⟩)
  have e : y ∉ D x := fun a => c ⟨((mem_cut _).mp (g.sub x a)).1,((mem_cut _).mp (g.sub x a)).2.1⟩
  have f : x ∉ D y := fun a => c ⟨((mem_cut _).mp (g.sub y a)).2.1,((mem_cut _).mp (g.sub y a)).1⟩
  have k : y ∈ (fill G N X).nb x := mem_filter.mpr
    ⟨hy,Or.inr (by by_contra! z; exact c z)⟩
  simp [e,f,k]

omit [Fintype V] in
theorem recover (g : Directed (cut G X) N D h) : cut (fill G N X) X = N := by
  have ee : (cut (fill G N X) X).nb = N.nb := by
    funext x
    ext y
    rw [mem_cut]
    constructor
    · rintro ⟨a,b,c⟩
      exact (mem_filter.mp c).2.resolve_right (by simp [a,b])
    intro a
    obtain ⟨b,c,e⟩ := (mem_cut _).mp (g.keep x a)
    exact ⟨b,c,mem_filter.mpr ⟨e,Or.inl a⟩⟩
  exact (show ∀ A B : Network V, A.nb = B.nb → A = B by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl) _ _ ee

theorem inherit_pinned (g : Directed (cut G X) N D h) (e : Data G ℓ C₀ r R P j h)
    (cost : Price ℓ C₀ R j h L d) (hL : 0 < L) : Weak N L d := by
  have hh := induced (move (filled g) e cost hL) hL.le X
  rwa [recover g] at hh
#print axioms inherit_pinned

end Stable65
