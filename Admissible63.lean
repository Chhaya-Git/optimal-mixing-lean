module
public import Inherit63

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows63
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61 Cut62
variable {a w u r ℓ m C₀ P : ℝ}
variable {R t : ℝ}

structure Graph (G : Network V) (ℓ C₀ r R P h : ℝ) : Prop where
  js : JS G ℓ C₀ r
  cut : Cuts G r R
  signs : 0 ≤ r ∧ 0 ≤ C₀ ∧ 0 ≤ ℓ ∧ 0 ≤ R ∧ 0 < P ∧ 0 < h
  wide : 4*R ≤ r*P
  sparse : 2*(3*r*P+2*R) ≤ h

def Cost (ℓ C₀ R h L d : ℝ) :=
  ∃ z u : ℝ, 0 < z ∧ 0 ≤ u ∧ h*L ≤ z^2 ∧
    C₀^2 * ((ℓ*L^2+(9+9*(R*L))*L)*ℓ) ≤ u^2 ∧ u+2*z ≤ d

theorem activate (g : Graph G ℓ C₀ r R P h) (e : Cost ℓ C₀ R h L d)
    (hL : 0 < L) : Weak G L d := by
  obtain ⟨hr,hc,hl,hR,hP,hh⟩ := g.signs
  obtain ⟨v,u,hv,hu,hv₀,hu₀,hd⟩ := e
  refine Cut62.derive (w:=R*L) (P:=P) (h:=h) (z:=v) (u:=u) (C₀:=C₀) (ℓ:=ℓ) (r:=r)
    ⟨g.js,⟨hr,hc,hl,mul_nonneg hR hL.le,hP,hh,hv,hu⟩,
      fun _ hp => rows g.cut hr hL g.wide le_rfl hp,?_,hv₀,hu₀,hd⟩ hL
  exact fun _ hX => remove_edges g.cut hr hR hX hh.le g.sparse

def Bound (G : Network V) (L H d : ℝ) (K : V → ℝ) :=
  ∃ (A : Network V) (pins : Finset V) (ℓ C₀ r R P h : ℝ),
    G = cut A pins ∧ Graph A ℓ C₀ r R P h ∧
    (Cost ℓ C₀ R h L d ∨ ∃ (D : V → Finset V) (X : Finset V) (u j z : ℝ),
      Directed G (cut G X) D j ∧ 0 < j ∧ 0 < z ∧ j*L ≤ z^2 ∧ u+2*z ≤ d ∧
      Cost ℓ C₀ R h (L/H) u ∧ ∀ x ∉ X, H ≤ K x)

theorem consequence (e : Bound G L H d K) (hh : 0 < H) (hL : 0 < L) :
    Pale61.Bound G L H d K := by
  obtain ⟨A,pins,_,_,_,_,_,_,rfl,g,hc⟩ := e
  rcases hc with c|⟨D,X,u,j,t,k,hj,ht,hb,he,a,hx⟩
  · exact Or.inl (induced (activate g c hL) hL.le pins)
  have hq := div_pos hL hh
  exact Or.inr ⟨D,X,u,j,t,k,hj,ht,hb,he,induced (activate g a hq) hq.le pins,hx⟩
#print axioms consequence

end Rows63
