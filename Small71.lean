module
public import Length71

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Scale71
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Moment70
variable {G : Network V} {A B S T : Finset V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}

namespace Shape
variable (h : Shape n d ℓ L v)
include h

lemma rate : 1/(d:ℝ) +
    (2*((sites n d v L:ℝ)+order ℓ (sites n d v L))+3*d+4)/n ≤ 1/ℓ := by
  have hg := h.graph
  have ho := h.toData.order
  have hn := h.hn
  have hd := h.hd
  have hl := h.hℓ
  have he := h.kHi
  have hp := h.pHi
  have hr : 1 ≤ ℓ := by linarith [h.hl]
  have hw : 1 ≤ ℓ^3 := one_le_pow₀ hr
  have hu : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hr (by decide)
  have ha : (d:ℝ)*n + ((2*((sites n d v L:ℝ)+order ℓ (sites n d v L))+3*d+4)*d)*ℓ
      ≤ (d:ℝ)*n + 13*ℓ^4*n := by
    have hg' : ((2*((sites n d v L:ℝ)+order ℓ (sites n d v L))+3*d+4)*d) ≤
        13*ℓ^3*n := by
      linarith only [hg,ho,he,hp,mul_le_mul_of_nonneg_right hw hn.le,
        mul_le_mul_of_nonneg_right hu hn.le]
    linarith only [mul_le_mul_of_nonneg_right hg' hl.le]
  field_simp
  linarith only [ha,mul_le_mul_of_nonneg_right h.big hn.le,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (by decide : 1 ≤ 4)) hn.le),
    mul_nonneg (pow_nonneg hl.le 4) hn.le]

lemma pen : 3*n*(ℓ/(4*L)) ≤ 2*exp ℓ*sites n d v L := by
  have hp := h.pos
  have hv : (d:ℝ)*L ≤ n*ℓ/100 := by
    linarith only [mul_le_mul_of_nonneg_left h.upper h.hd.le,
      h.toData.order,mul_le_mul_of_nonneg_right h.hl h.hn.le,h.hn]
  rw [h.log,mul_div_assoc',div_le_iff₀ (by positivity)]
  linarith only [hv,mul_le_mul_of_nonneg_left h.lo h.hn.le,h.floor.2,
    mul_nonneg h.hn.le h.hℓ.le]

lemma power : 2*ℓ^3 ≤ exp (ℓ/4) := by
  have hl := DensityM50.logarithm h.toData
  have he : exp (3*log ℓ) = ℓ^3 := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log h.hℓ]
  rw [←he]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) (exp_pos _).le) ?_
  rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hl.2,h.hl])
#print axioms rate
end Shape

end Scale71
