module
public import Level72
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


namespace Giant
variable (h : Giant A ℓ)
include h

lemma intensity : (level ℓ A+1+2+A^2)/(1-A/ℓ) ≤ level ℓ A+2*A^2 := by
  have hl := h.pos
  have ha := h.apos
  have hp : 0 < 1-A/ℓ := by linarith only [h.width.2]
  have hx : (A/ℓ)*(level ℓ A+2*A^2) ≤ 2*A := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    have e : level ℓ A+2*A^2 ≤ 2*ℓ := by
      linarith only [h.hi,h.ample (by decide : 2 < 100),hl]
    linarith only [mul_le_mul_of_nonneg_left e ha.le]
  rw [div_le_iff₀ hp]
  linarith only [hx,h.strong (by decide : 1 < 2),h.big]

lemma count (ht : T ≤ A) :
    A^30 * (10000*(T*ℓ+1)) ≤ exp (A^32)*ℓ := by
  have hu : T*ℓ+1 ≤ 2*A*ℓ := by
    linarith only [mul_le_mul_of_nonneg_right ht h.pos.le,
      mul_le_mul h.major h.hl zero_le_one h.apos.le]
  have ha := h.apos
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ A^30 by positivity),
    mul_le_mul_of_nonneg_right (h.strong (by decide : 31 < 32)) h.pos.le,
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (A^32)) h.pos.le,
    h.pos,show 0 ≤ A^31*ℓ by have := h.pos;positivity]

lemma plentiful (ht : T ≤ A) (ht' : 0 < T) :
    A^30 ≤ exp ℓ/10000 *((1/(T*ℓ))/(1+1/(T*ℓ))*
    exp (-((level ℓ A+1+2+A^2)/(1-A/ℓ)))) := by
  have hl := h.pos
  have he : exp (A^32)*ℓ ≤ exp ℓ * exp (-((level ℓ A+1+2+A^2)/(1-A/ℓ))) := by
    calc
      _ = exp (A^32+Real.log ℓ) := by rw [exp_add,exp_log hl]
      _ ≤ _ := by
        rw [←exp_add,exp_le_exp]
        have hx := h.intensity
        unfold level at *
        linarith only [hx,h.log,h.strong (by decide : 32 < 100),
          h.mg (by decide : 2 ≤ 32),sq_nonneg A]
  have hf := (h.count ht).trans he
  rw [show 1/(T*ℓ)/(1+1/(T*ℓ))=1/(T*ℓ+1) by field_simp]
  field_simp at hf ⊢
  linarith only [hf]
#print axioms plentiful
end Giant

end Explicit72
