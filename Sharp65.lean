module
public import Fill65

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

def Rate (N : Network V) (L H d ℓ C₀ R j h : ℝ) (K : V → ℝ) :=
  Price ℓ C₀ R j h L d ∨ ∃ (D' : V → Finset V) (Y : Finset V) (u t z : ℝ),
    Directed N (cut N Y) D' t ∧ 0 < t ∧ 0 < z ∧ t*L ≤ z^2 ∧ u+2*z ≤ d ∧
      Price ℓ C₀ R j h (L/H) u ∧ ∀ x ∉ Y, H ≤ K x

theorem consequence (g : Directed (cut G X) N D h) (e : Data G ℓ C₀ r R P j h)
    (cost : Rate N L H d ℓ C₀ R j h K) (hH : 0 < H) (hL : 0 < L) : Pale61.Bound N L H d K := by
  rcases cost with u|⟨A,Y,k,t,v,c,ht,hv,hb,hu,u,hy⟩
  · exact Or.inl (inherit_pinned g e u hL)
  exact Or.inr ⟨A,Y,k,t,v,c,ht,hv,hb,hu,inherit_pinned g e u (div_pos hL hH),hy⟩
#print axioms consequence

end Stable65
