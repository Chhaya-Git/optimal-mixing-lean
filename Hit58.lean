module
public import Zero58

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Raise58
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Rows55 Cube
variable {a : V → ℝ}

omit [Fintype V] in
lemma hit (ha : ∀ y, 0 ≤ a y) (S : Finset V) (F B c : Finset V → ℝ)
    (hz : c ∅ = 1) (hc : ∀ I ⊆ S, 0 ≤ c I)
    (hb : ∀ I ⊆ S, 0 ≤ B I) (hd : ∀ I ⊆ S, B ∅ ≤ B I + 1) :
    (Cube.Z a S)⁻¹ * Cube.avg a (fun I => damp (B I)*F I^2) S ≤
      4 * Cube.avg a (fun I => c I * (damp (B I)*F I^2)) S + 4 * Cube.D a F S := by
  let R := fun I => c I * (damp (B I)*F I^2)
  have p : 0 < Cube.Z a S := zero_lt_one.trans_le (normalization a ha S)
  have r : R ∅ ≤ Cube.avg a R S := by
    have e := single_le_sum (s:=S.powerset) (f:=fun j => Cube.mass a j * R j)
      (fun j hj => mul_nonneg (Cube.nn a ha j)
        (mul_nonneg (hc _ (mem_powerset.mp hj)) (mul_nonneg (Rows55.positive _).le (sq_nonneg _))))
      (mem_powerset.mpr (empty_subset _))
    simp only [Cube.mass,prod_empty,one_mul] at e
    exact e

  have h : Cube.avg a (fun I => damp (B I)*F I^2) S ≤
      (4 * Cube.avg a R S)*Cube.Z a S +
      2 * Cube.avg a (fun I => (F I - F ∅)^2) S := by
    unfold Cube.Z Cube.avg
    conv_rhs =>
      lhs; rw [mul_sum]
    conv_rhs =>
      rhs; rw [mul_sum]
    rw [←sum_add_distrib]
    refine sum_le_sum fun I hi => ?_
    have u := mem_powerset.mp hi
    have e := Rows55.one (hb I u) (hd I u) (show (0:ℝ) ≤ 1 by norm_num) le_rfl
      (F I) (F ∅)
    have y : damp (B I)*F I^2 ≤ 4 * Cube.avg a R S + 2*(F I - F ∅)^2 := by
      unfold R at r ⊢
      rw [hz] at r
      linarith only [r,e]
    unfold Cube.avg at y
    linarith only [mul_le_mul_of_nonneg_left y (Cube.nn a ha I)]
  rw [inv_mul_le_iff₀ p]
  change _ ≤ _ * (4 * Cube.avg a R S + _)
  linarith only [h,at_zero ha F S]

end Raise58
