module
public import Outside62

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Cut62
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61
variable {a w u r ℓ m C₀ P : ℝ}

/-- The row hypothesis is stated for sums over sets, with no union bound
over the vector. The single edge orientation can depend on the exceptional set. -/
structure Inputs (G : Network V) (L d ℓ C₀ r w P h z u : ℝ) : Prop where
  js : JS G ℓ C₀ r
  signs : 0 ≤ r ∧ 0 ≤ C₀ ∧ 0 ≤ ℓ ∧ 0 ≤ w ∧ 0 < P ∧ 0 < h ∧ 0 < z ∧ 0 ≤ u
  avg : ∀ p : V → ℝ, (∀ x, p x ^2 ≤ L) →
    Averages (total G p) (r * ∑ x, p x ^ 2) w P
  small : ∀ X : Finset V, (X.card : ℝ) ≤ 2*P →
    ∃ D : V → Finset V, Directed G (cut G X) D h
  payments : h*L ≤ z^2 ∧ C₀^2 * ((ℓ*L^2+(9+9*w)*L)*ℓ) ≤ u^2 ∧ u+2*z ≤ d

theorem derive (e : Inputs G L d ℓ C₀ r w P h z u) (hL : 0 < L) :
    Weak G L d := by
  intro p _ hp hrow f
  obtain ⟨hr,hc,hl,hw,hP,hh,hz,hu⟩ := e.signs
  obtain ⟨X,hX,mx⟩ := outside (e.avg p hp) hP
  obtain ⟨D,dX⟩ := e.small X hX
  obtain ⟨hz₀,hu₀,hd⟩ := e.payments
  have hn : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hm := mul_nonneg hr (sum_nonneg (s:=univ) fun x _ => sq_nonneg (p x))
  linarith only [bulk e.js hr hc hl hL hm hw hp hrow mx hu hu₀ f,
    oriented dX p f hrow hh hz hz₀,mul_le_mul_of_nonneg_right hd hn]

def Sufficient (G : Network V) (L d : ℝ) :=
  ∃ ℓ C₀ r w P h z u, Inputs G L d ℓ C₀ r w P h z u

def Bound (G : Network V) (L H d : ℝ) (K : V → ℝ) :=
  Sufficient G L d ∨ ∃ (D : V → Finset V) (X : Finset V) (u h z : ℝ),
    Directed G (cut G X) D h ∧ 0 < h ∧ 0 < z ∧ h*L ≤ z^2 ∧ u+2*z ≤ d ∧
    Sufficient G (L/H) u ∧ ∀ x ∉ X, H ≤ K x

theorem consequence (h : Bound G L H d K) (hh : 0 < H) (hL : 0 < L) :
    Pale61.Bound G L H d K := by
  rcases h with ⟨_,_,_,_,_,_,_,_,g⟩|⟨D,X,u,j,t,g,hj,ht,hb,he,⟨_,_,_,_,_,_,_,_,a⟩,hx⟩
  · exact Or.inl (derive g hL)
  exact Or.inr ⟨D,X,u,j,t,g,hj,ht,hb,he,derive a (div_pos hL hh),hx⟩
#print axioms consequence

end Cut62
