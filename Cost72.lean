module
public import Board72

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

lemma eta : 2050*A^2*(8*(A/ℓ)*(d+1)) ≤ (n*ℓ/(8*d))*(A^5*d^2/(n*ℓ^2)) := by
  have hl := g.pos
  have hd := g.hd
  have hn := g.hn
  have ha := g.apos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (g.strong (by decide : 0 < 2)) hd.le,g.hp]

lemma beta : 2050*A^2*(4*(A/ℓ)*(4*d^3/n)^2*n) ≤ (n*ℓ/(8*d))*(1/A^4) := by
  have hl := g.pos
  have hd := g.hd
  have hn := g.hn
  have ha := g.apos
  have ht := g.ample (by decide : 7 < 100)
  have hm : d^7 ≤ n^2 := (pow_le_pow_right₀ g.hp (by decide : 7 ≤ 12)).trans (by
    rw [show (12:ℕ)=6*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) g.wide _)
  have hp : 1049600*A^7 ≤ ℓ^2 := by
    linarith only [ht,le_self_pow₀ g.hl (by decide : 2 ≠ 0),show 0 ≤ A^7 by positivity]
  field_simp
  linarith only [mul_le_mul hp hm (by positivity) (sq_nonneg ℓ)]

lemma sparse (hv : v ≤ ℓ) : 3*(d/10000) ≤ d/n*(n/1024-100*(A/ℓ)*(v+1+2)*n/(A^2)^2) := by
  have hl := g.pos
  have hd := g.hd
  have hn := g.hn
  have ha := g.apos
  field_simp
  linarith only [hv,g.hl,mul_le_mul_of_nonneg_left
    (g.strong (by decide : 0 < 3)) hl.le]

lemma many : 100*d*n + d/10000*(2*2*n) ≤ (n*√ℓ/d-X)*(d/10000)^2 := by
  have h₁ : 10^12 ≤ √ℓ := by
    rw [le_sqrt (by norm_num) g.pos.le]
    linarith only [g.ample (by decide : 0 < 100)]
  have hd := g.hd
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ g.hn.le,g.few,g.hn]
#print axioms many
end Board

end Explicit72
