module
public import Variance55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

namespace Cube
variable {S : Finset V} {x : V} (a : V → ℝ) (F : Finset V → ℝ)
omit [Fintype V] in
lemma corner (ha : ∀ x, 0 ≤ a x) (S : Finset V) :
    (∑ x ∈ S, a x)*F ∅^2 ≤ 2*avg a (fun I => F I^2) S + 2*D a F S := by
  have hv : (∑ x ∈ S, a x * F {x}^2) ≤ avg a (fun I => F I^2) S := by
    let f := fun I => mass a I * F I ^ 2
    have e : (∑ x ∈ S, a x * F {x}^2) =
        ∑ I ∈ S.image (fun x => {x} : V → Finset V), f I := by
      rw [sum_image]
      · simp [f,mass]
      intro x _ y _ h
      simpa using h
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun I _ _ => mul_nonneg (nn a ha I) (sq_nonneg _))
    intro I hI
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hI
    exact mem_powerset.mpr (singleton_subset_iff.mpr hx)
  have hd : (∑ x ∈ S, a x * (F ∅ - F {x})^2) ≤ D a F S := by
    unfold D avg
    have e := single_le_sum (s:=S.powerset)
      (f:=fun I => mass a I * ∑ v ∈ S \ I, a v * (F I - F (insert v I))^2)
      (fun I _ => mul_nonneg (nn a ha I) (sum_nonneg fun x _ =>
        mul_nonneg (ha x) (sq_nonneg _))) (mem_powerset.mpr (empty_subset S))
    simpa [mass] using e
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)))
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  linarith only [mul_le_mul_of_nonneg_left
    (show F ∅ ^ 2 ≤ 2*F {x}^2+2*(F ∅-F {x})^2 by nlinarith [sq_nonneg (F ∅ - 2*F {x})]) (ha x)]

omit [Fintype V] in
theorem branch (ha : ∀ x, 0 ≤ a x) (S : Finset V) {b : ℝ} (hb : b ≤ 1)
    (h : avg a F S = 0) :
    avg a (fun I => F I^2) S + (b + (∑ x ∈ S, a x))*F ∅^2 ≤ 6 * D a F S := by
  have hp : 0 < Z a S := lt_of_lt_of_le zero_lt_one (normalization a ha S)
  have hv := variance a F ha S
  rw [var,h,zero_pow (by decide : 2 ≠ 0),sub_zero] at hv
  have he := single_le_sum (s:=S.powerset) (f:=fun I => mass a I * F I^2)
    (fun I _ => mul_nonneg (nn a ha I) (sq_nonneg _)) (mem_powerset.mpr (empty_subset S))
  have ht : F ∅^2 ≤ avg a (fun I => F I^2) S := by simpa [mass,avg] using he
  linarith only [ht,le_of_mul_le_mul_left hv hp,corner a F ha S,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (F ∅))]
#print axioms branch
end Cube
end Rows55
