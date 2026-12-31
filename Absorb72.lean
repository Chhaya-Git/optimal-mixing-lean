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

lemma price (he : d = exp ℓ) : Lift52.price ℓ 10000 ≤ d := by
  unfold Lift52.price
  rw [←he]
  have hs : √d ≤ d := by
    rw [sqrt_le_iff]
    exact ⟨g.hd.le,le_self_pow₀ g.hp (by decide)⟩
  have hl := g.pos
  field_simp
  linarith only [hs,g.hd,mul_le_mul_of_nonneg_left g.hl g.hd.le]

lemma absorbPrice (he : d = exp ℓ) (hmin : 10^36 ≤ ℓ) :
    (A^5*d^2/(n*ℓ^2))*A^2*64*(Allowance50.cutoff n d ℓ/2+Lift52.price ℓ 10000) ≤
      1/10^10/4 := by
  have hu := (Allowance50.margins hmin ((Allowance50.wide hmin).trans_eq he.symm) g.wide).2.2
  have hl := g.pos
  have ha := g.apos
  have hd := g.hd
  have hn := g.hn
  have ht : Allowance50.cutoff n d ℓ/2+Lift52.price ℓ 10000 ≤ 2*Allowance50.cutoff n d ℓ := by
    linarith only [g.price he,hu,hd]
  refine (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ A^5*d^2/(n*ℓ^2)*A^2*64 by positivity)).trans ?_
  unfold Allowance50.cutoff
  field_simp
  linarith only [g.ample (by decide : 7 < 100),hl,le_self_pow₀ g.hl (by decide : 15 ≠ 0)]

lemma pay (he : d = exp ℓ) (hmin : 10^36 ≤ ℓ) :
    1/A^2+A^4*(8/ℓ)+(A^5*d^2/(n*ℓ^2))*A^2*64*
    (Allowance50.cutoff n d ℓ/2+Lift52.price ℓ 10000) ≤ 1/10^10/2 := by
  linarith only [g.absorbPrice he hmin,g.absorb]
#print axioms pay
end Board

end Explicit72
