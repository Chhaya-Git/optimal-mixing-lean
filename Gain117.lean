module
public import Witness117

@[expose] public section

/-! The quadratic gap survives the multiplicative errors in the two Taylor estimates. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {N : C → Finset C} {x F : C → C → ℝ}
  {d D M I V E a b : ℝ}

theorem scalar_gain117 (hd : 1 ≤ d) (hM : 0 < M) (hE : 0 ≤ E) (hi : I ≤ E)
    (hw : (1/2 + 1/(4*d))*E ≤ 2*I - V)
    (ha : a ≤ -(d*M*I) + (1+1/(100*d))*(d*M*V)/2)
    (hb : b ≤ (1+1/(100*d))*M*E/2) :
    a + d/2*b ≤ -(M/10)*E := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have h₁ : d*E/2 + E/4 ≤ 2*d*I - d*V := by
    have hm := mul_le_mul_of_nonneg_left hw hd'.le
    rw [←mul_assoc, mul_add, show d*(1/(4*d)) = 1/4 by field_simp] at hm
    linarith only [hm]
  have hv : V ≤ 2*E := by
    have h : 0 ≤ (1/2 + 1/(4*d))*E := by positivity
    linarith only [hw,h,hi]
  have he : d/2*b ≤ d*M*E/4 + M*E/400 := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ d/2)).trans_eq ?_
    field_simp
    ring
  have hg : (1+1/(100*d))*(d*M*V)/2 = d*M*V/2 + M*V/200 := by
    field_simp
    ring
  rw [hg] at ha
  linarith only [ha,he,mul_le_mul_of_nonneg_left h₁ hM.le,
    mul_le_mul_of_nonneg_left hv hM.le,mul_nonneg hM.le hE]

theorem gain117 (hcard : ∀ i, ((N i).card:ℝ) = D)
    (hD : 0 < D) (hd : 1 ≤ d) (hM : 0 < M) (hw : witness117 N F D d x)
    (ha : a ≤ -(d*M*inner117 N (test117 N D d x) x) +
      (1+1/(100*d))*(d*M*varForm117 N F d (test117 N D d x))/2)
    (hb : b ≤ (1+1/(100*d))*M*normSq117 N x/2) :
    a + d/2*b ≤ -(M/10)*normSq117 N x := by
  refine scalar_gain117 hd hM (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ?_ hw ha hb
  rw [test_inner117 hcard hD hd]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le
    zero_lt_one hd |>.trans_eq (by norm_num : (1:ℝ)/1 = 1)))
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hD.le))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.scalar_gain117
#print axioms PaperB.Overlap107.gain117
