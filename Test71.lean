module
public import Small71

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

theorem test : Test n d (sites n d v L) (order ℓ (sites n d v L)) ℓ
    L v (2*n*unitCost v L) (unitCost v L) (ℓ/(4*L)) (1/ℓ) := by
  have hn := h.hn
  have hd := h.hd
  have hp := h.pos
  have hl := h.hℓ
  refine ⟨Nat.cast_pos.mp hd,h.exists_sites,h.count_sites,h.count_rows,hp.le,
    by linarith only [h.upper],h.rate,(div_le_one hl).mpr (by linarith [h.hl]),
    exp_pos _,?_,h.pen,?_,?_⟩
  · rw [h.log]
    linarith only [h.kLo,mul_pos hl hn]
  · rw [h.log,div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith only [h.floor.1]
  have ht : exp (-L*(ℓ/(4*L))) = 1/exp (ℓ/4) := by
    rw [show -L*(ℓ/(4*L)) = -(ℓ/4) by field_simp,exp_neg,one_div]
  have hu : (order ℓ (sites n d v L):ℝ)*(1/exp (ℓ/4)) ≤ n/(d:ℝ) := by
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (exp_pos _) hd]
    linarith only [h.pHi,mul_le_mul_of_nonneg_left h.power hn.le]
  rw [h.log,ht]
  have he : 32*1024*ℓ*n/d + (n:ℝ)/d ≤ n*unitCost v L := by
    rw [← add_div,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left h.enough hn.le,
      mul_le_mul_of_nonneg_right h.hl hn.le,hn]
  linarith only [he,hu]

lemma net : v-2 ≤ (d:ℝ)/n*(L*((sites n d v L:ℝ)-1)) := by
  have hn := h.hn
  rw [div_mul_eq_mul_div,le_div_iff₀ hn]
  linarith only [h.floor.2,h.toData.order,h.hd,
    mul_le_mul_of_nonneg_left h.upper h.hd.le]

lemma gain : (order ℓ (sites n d v L):ℝ)*(v-2*L*v-3) ≤
    priceCut n d L (1/ℓ) (sites n d v L) (order ℓ (sites n d v L)) := by
  have h₁ : 0 ≤ 1-2*L := by linarith only [h.upper]
  have hl := h.hℓ
  have h₂ : 0 ≤ 1-1/ℓ := sub_nonneg.mpr ((div_le_one hl).mpr (by linarith [h.hl]))
  have h₃ : 0 ≤ v-2 := by linarith only [h.hl,h.lo]
  have h₄ : 0 ≤ 2*L := by linarith [h.pos]
  have h₅ : 1/ℓ*v ≤ 1 := by rw [one_div,inv_mul_le_iff₀ hl,mul_one];exact h.hi
  have e : v-2*L*v-3 ≤ (1-1/ℓ)*(1-2*L)*((d:ℝ)/n*(L*((sites n d v L:ℝ)-1))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.net (mul_nonneg h₂ h₁))
    linarith only [h₅,h₄,mul_nonneg (mul_nonneg (one_div_nonneg.mpr hl.le) h₄) h₃,
      (one_div_pos.mpr hl)]
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ)
    (order ℓ (sites n d v L)))).trans_eq (by unfold priceCut; ring)
#print axioms test
#print axioms gain
end Shape

end Scale71
