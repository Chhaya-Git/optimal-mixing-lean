module
public import Supply65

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

open Raise58 Next57 Lift52 Independent44
variable {C : Type*} {A : V → Finset C} {i : C} {t₀ : LState (cut G X) A} {b : ℝ}


def Estimate (ℓ C₀ R j a j₀ d L H u : ℝ) (s : Space i t₀) (b : ℝ) :=
  Price ℓ C₀ R j 2 L u ∨
    (∃ v z, 0 < z ∧ j₀*L ≤ z^2 ∧ v+2*z ≤ u ∧ Price ℓ C₀ R j 2 (L/H) v) ∧
    (∃ S, Large S X d a H (fun y => Local56.P b y s))

variable {j₀ : ℝ}

theorem spectrum (g : Directed (cut G X) N D 2) (spec : Centred45.residual G d)
    (k : regular (cut G X) N) (hb : 0 < b) (s : Space i t₀)
    (e : Data G ℓ C₀ r R P j 2) (hL : 0 < L) (hH : 0 < H)
    (hj₀ : 0 < j₀) (hs : few G a j₀)
    (hs₀ : Estimate ℓ C₀ R j a j₀ d L H u s b) :
    Pale61.Bound N L H u (fun x => M N b x s) := by
  refine consequence g e ?_ hH hL
  rcases hs₀ with u₀|⟨⟨v,z,hz,hb₀,hz₀,hp⟩,S,hS⟩
  · exact Or.inl u₀
  obtain ⟨Y,hy,hr⟩ := rich g spec k hb s hS
  have sub : ∀ x, N.nb x ⊆ G.nb x :=
    fun x _ a => ((mem_cut G).mp (g.keep x a)).2.2
  obtain ⟨D',hd'⟩ := sparse_edges sub hj₀.le (hs Y hy)
  exact Or.inr ⟨D',Y,v,j₀,z,hd',hj₀,hz,hb₀,hz₀,hp,hr⟩
#print axioms spectrum

end Stable65
