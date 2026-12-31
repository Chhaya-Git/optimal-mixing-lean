module
public import Price72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


namespace Giant
variable (h : Giant A ℓ)
include h

lemma highCharge : 4*(1/A^7)+6*(1/A^7+152*(A/ℓ))+
    16*(1/A^6+A^2)*(A/ℓ)*A^30 ≤ 1/A^3 := by
  have ha := h.apos
  have hl := h.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (h.strong (by decide : 0 < 4)) hl.le,
    h.ample (by decide : 8 < 100),h.ample (by decide : 32 < 100),
    h.ample (by decide : 40 < 100),hl,one_le_pow₀ (n:=40) h.major]

lemma width : 1/ℓ ≤ A/ℓ ∧ A/ℓ ≤ 1/(10^8) := by
  have hl := h.pos
  refine ⟨div_le_div_of_nonneg_right h.major hl.le,?_⟩
  field_simp
  linarith only [h.ample (by decide : 1 < 100),h.apos]

lemma spare : 1/A^3*A^2 ≤ 1/100/2 := by
  have ha := h.apos
  field_simp
  linarith only [h.big]

lemma absorb : 1/A^2 + A^4*(8/ℓ) ≤ 1/10^10/4 := by
  have ha := h.apos
  have hl := h.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (h.strong (by decide : 0 < 2)) hl.le,
     h.ample (by decide : 6 < 100),hl]

lemma gap : 2050*A^2 ≤ A^4 := by
  linarith only [h.strong (by decide : 2 < 4),sq_nonneg A]

end Giant

end Explicit72
