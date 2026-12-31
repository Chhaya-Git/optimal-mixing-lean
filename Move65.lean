module
public import Both65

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

structure Data (G : Network V) (ℓ C₀ r R P j h : ℝ) : Prop where
  js : JS G ℓ C₀ r
  cut : Cuts G r R
  signs : 0 ≤ r ∧ 0 ≤ C₀ ∧ 0 ≤ ℓ ∧ 0 ≤ R ∧ 0 < P ∧ 0 < j ∧ 0 < h
  wide : 4*(R+h) ≤ r*P
  sparse : 2*(3*r*(2*P)+2*(R+h)) ≤ j

def Price (ℓ C₀ R j h L d : ℝ) :=
  let w := (R+h)*L
  ∃ z v u : ℝ, 0 < z ∧ 0 < v ∧ 0 ≤ u ∧ j*L ≤ z^2 ∧
    h*((9+9*w)*L) ≤ v^2 ∧ C₀^2 * ((ℓ*L^2+(9+9*w)*L)*ℓ) ≤ u^2 ∧
    u+2*v+2*z ≤ d

/-- The graph inputs are taken before deleting a bounded-outdegree graph.
The row constraints only need to hold after the deletion. -/
theorem move (g : Directed G N D h) (e : Data G ℓ C₀ r R P j h)
    (cost : Price ℓ C₀ R j h L d) (hL : 0 < L) : Weak N L d := by
  intro p _ hp hrow f
  obtain ⟨hr,hc,hl,hR,hP,hj,hh⟩ := e.signs
  obtain ⟨u₀,v,u,hu₀,hv,hu,hu₁,hv₁,hu₂,hd⟩ := cost
  have hc' := transfer g e.cut
  obtain ⟨X₁,s₁,h₁⟩ := outside (rows hc' hr hL e.wide le_rfl hp) hP
  have lo : 4*R ≤ r*P := by linarith only [hh,e.wide]
  obtain ⟨X₂,s₂,h₂⟩ := outside
    (rows e.cut hr hL lo (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hh.le) hL.le) hp) hP
  let X := X₁ ∪ X₂
  have tt : (X.card : ℝ) ≤ 2*(2*P) := by
    have b : (X.card : ℝ) ≤ X₁.card + (X₂.card:ℝ) := by exact_mod_cast card_union_le X₁ X₂
    linarith only [s₁,s₂,b]
  obtain ⟨A,ha⟩ := remove_edges hc' hr (add_nonneg hR hh.le) tt hj.le e.sparse
  have hn : 0 ≤ ∑ x, f x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hm := mul_nonneg hr (sum_nonneg (s:=univ) fun x _ => sq_nonneg (p x))
  have h₃ := mixed_bulk (X:=X) g hh hv hv₁ e.js hr hc hl hL hm
    (mul_nonneg (add_nonneg hR hh.le) hL.le) hp hrow
    (fun x hx => h₁ x fun b => hx (mem_union_left _ b))
    (fun x hx => h₂ x fun b => hx (mem_union_right _ b)) hu hu₂ f
  linarith only [h₃,oriented ha p f hrow hj hu₀ hu₁,mul_le_mul_of_nonneg_right hd hn]
#print axioms move

end Stable65
