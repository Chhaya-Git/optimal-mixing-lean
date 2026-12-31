module
public import Loss93
public import Outside91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87

def releaseRate := exp (-2*2055)/2
def hitRate := 1-exp (-releaseRate)

lemma rate_pos : 0 < hitRate ∧ hitRate ≤ 1 := by
  have hp : 0 < releaseRate := by unfold releaseRate; positivity
  exact ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hp)),sub_le_self _ (exp_pos _).le⟩

theorem increase {V : Type*} (S : Finset V) (u v p : V → ℝ)
    {B ℓ a : ℝ} (hl : 2 ≤ ℓ) (ha : 0 ≤ a) (hb : 4 ≤ hitRate*B)
    (h₁ : B*ℓ*a < ∑ x ∈ S, min (u x) ℓ)
    (h₂ : (∑ x ∈ S, (u x - v x)) ≤ 2*a)
    (hv : ∀ x ∈ S, v x ≤ u x)
    (hp : ∀ x ∈ S, hitRate*min (v x/ℓ) 1 ≤ p x) :
    2*a < ∑ x ∈ S, p x := by
  have hl' : 0 < ℓ := by linarith
  have ht : (∑ x ∈ S, min (u x) ℓ) ≤
      (∑ x ∈ S, min (v x) ℓ) + ∑ x ∈ S, (u x-v x) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rcases le_total (v x) ℓ with h|h
    · rw [min_eq_left h]
      linarith only [min_le_left (u x) ℓ]
    · rw [min_eq_right h]
      linarith only [hv x hx,min_le_right (u x) ℓ]
  have hm : hitRate*(∑ x ∈ S, min (v x) ℓ) ≤ (∑ x ∈ S, p x)*ℓ := by
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro x hx
    have h := mul_le_mul_of_nonneg_right (hp x hx) hl'.le
    rw [mul_assoc,min_mul_of_nonneg _ _ hl'.le,div_mul_cancel₀ _ hl'.ne', one_mul] at h
    exact h
  have hs : B*ℓ*a-2*a < ∑ x ∈ S, min (v x) ℓ := by linarith only [h₁,h₂,ht]
  have hi := (mul_lt_mul_of_pos_left hs rate_pos.1).trans_le hm
  apply lt_of_mul_lt_mul_right _ hl'.le
  apply lt_of_le_of_lt _ hi
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hl'.le ha),
    mul_le_mul_of_nonneg_right rate_pos.2 ha,mul_le_mul_of_nonneg_right hl ha,ha]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.increase
