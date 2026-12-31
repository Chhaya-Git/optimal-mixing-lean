module
public import Board72
public import High72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


namespace Board
variable (g : Board A ℓ d n X)
include g

lemma site : A/ℓ ≤ 1 := g.width.2.trans (by norm_num)
lemma room : 100 ≤ ℓ := by
  linarith only [g.ample (by decide : 0 < 100)]
lemma localMass : d/n*(X*(A/ℓ)) ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ g.hn]
  linarith only [mul_le_mul_of_nonneg_right g.few (show 0 ≤ A/ℓ from g.width.1.trans'
    (by have := g.pos; positivity)),mul_le_mul_of_nonneg_left g.site g.hn.le]

lemma area : d/n*((d+1)*(d+1)*(A/ℓ)) ≤ 4*d^3/n := by
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ g.hn.le
  linarith only [g.disc,mul_le_mul_of_nonneg_left g.site
    (show 0 ≤ d*(d+1)^2 by have := g.hp;positivity)]

lemma deep : d/n*((d+1)*(d+1)*(d+1)*(A/ℓ)) ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ g.hn]
  have he : 8*d^4 ≤ d^5 := by
    linarith only [mul_le_mul_of_nonneg_right (g.room.trans g.high) (show 0 ≤ d^4 by positivity),
      show 0 ≤ d^4 by positivity]
  linarith only [g.le_n (by decide : 5 ≤ 6),g.bulk,he,mul_le_mul_of_nonneg_left g.site
    (show 0 ≤ d*(d+1)^3 by have := g.hp;positivity)]

lemma ramp (hv : ℓ/2 ≤ v) (he : 100*d*A*ε ≤ ℓ^2*n) :
    RampCost n d (A/ℓ) v ε X (n/d) (d+1) (4*d^3/n) (n*ℓ/(8*d)) (v+1) (ℓ/8) := by
  have hl := g.pos
  have hd := g.hd
  have hn := g.hn
  refine ⟨by positivity,by positivity,g.area,g.deep,by linarith only [g.localMass],?_,?_⟩
  · have h₁ : d/n*(A/ℓ*ε) ≤ ℓ/100 := by field_simp;linarith only [he]
    have h₂ : d/n*(n/d*(A/ℓ)) ≤ 1 := by
      rw [show d/n*(n/d*(A/ℓ))=A/ℓ by field_simp]
      exact g.site
    linarith only [h₁,h₂,g.localMass,g.room]
  have h₁ : d/n*(n*ℓ/(8*d)) = ℓ/8 := by field_simp
  have h₂ : d/n*(n/d*(A/ℓ)) = A/ℓ := by field_simp
  have h₃ : 4*d^3/n ≤ 4 := by
    rw [div_le_iff₀ hn]
    linarith only [g.le_n (by decide : 3 ≤ 6)]
  linarith only [h₁,h₂,h₃,g.site,g.area,hv,g.room]
#print axioms ramp
end Board

end Explicit72
