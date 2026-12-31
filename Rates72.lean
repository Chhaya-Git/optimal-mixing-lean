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

lemma twice : 2*(A/ℓ) ≤ (1/A^7)^2 := by
  have ha := h.apos
  have hl := h.pos
  field_simp
  linarith only [h.ample (by decide : 15 < 100),hl]

lemma majorPrice : Stable65.Price ℓ 140000 (1024*ℓ) (70000*ℓ) 2 (A/ℓ)
    (1/A^6 + A^2) := by
  have ha := h.apos
  have hl := h.pos
  have g : A^2 ≤ 1/A^6+A^2 := by linarith only [show 0 < 1/A^6 by positivity]
  apply price h.hl (by positivity) (by positivity) (h.basic.trans g)
  refine h.basic.trans ?_
  exact g.trans (le_self_pow₀ ((one_le_pow₀ h.major).trans g) (by decide))

lemma minorPrice : Stable65.Price ℓ 140000 (1024*ℓ) (70000*ℓ) 2 (A/ℓ/A^30)
    (1/A^7) := by
  have ha := h.apos
  have hl := h.pos
  apply price h.hl (by positivity) (by positivity)
  · field_simp
    linarith only [h.big,h.mg (by decide : 1 ≤ 22)]
  · field_simp
    linarith only [h.big,h.mg (by decide : 1 ≤ 15)]

set_option maxHeartbeats 6600000 in
lemma tiny : ThresholdBD50.limit ℓ*(A/ℓ) ≤ (1/A^7)^2 := by
  have ha := h.apos
  have hl := h.pos
  have hp : 0 < Real.log ℓ := (show 0 < A^100 by positivity).trans_le h.log
  have hu : (ThresholdBD50.density ℓ:ℝ) ≤ 20*ℓ/A^100+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20*ℓ/Real.log ℓ)).le.trans
       (by gcongr;exact h.log)
  unfold ThresholdBD50.limit
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4))
    (show 0 ≤ A/ℓ by positivity)).trans ?_
  field_simp
  linarith only [h.power, mul_le_mul_of_nonneg_left (h.mg (by decide : 1 ≤ 85)) hl.le,
    mul_le_mul_of_nonneg_right h.big hl.le,hl]

lemma smallCut : 1/A^7+2*(1/A^7) ≤ 1/A^6 := by
  have ha := h.apos
  field_simp
  linarith only [h.big]

lemma lowCharge : 1/A^7+2304*(A/ℓ)^2+4*(1/A^7)+2050*(1/A^6)+1/A^4 ≤ 1/A^2 := by
  have hu : (A/ℓ)^2 ≤ (1/A^7)^2 := by
    have ha := h.apos
    have hl := h.pos
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    exact (h.mg (by decide : 8 ≤ 100)).trans h.power
  have ha := h.apos
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2304))) (le_refl _))
    (le_refl _)) (le_refl _)) ?_
  field_simp
  linarith only [h.strong (by decide : 10 < 12),h.mg (by decide : 7 ≤ 10),
    h.mg (by decide : 8 ≤ 10),one_le_pow₀ (n:=10) h.major]
#print axioms tiny
end Giant

end Explicit72
