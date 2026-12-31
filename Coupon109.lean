module
public import CouponRow109

@[expose] public section

/-! Sum the conditional coupon bound. The price for losing the source
column and for changing the word law is shared by all rows, including
unmatched ones. Hence the estimate holds for every positive matched
diagonal source, even before the two truncations defining sources108. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ} {ℓ r : ℝ}

private def charge109 (x : Fin q → Fin q → ℝ) (r : ℝ) (j : Fin q) :=
  if j ∈ J x then 1/2*min 1 (r*(1-R x j j)) else 999/1000

private theorem charge_total109 (x : Fin q → Fin q → ℝ) (r : ℝ) :
    ∑ j, charge109 x r j = 999/1000*missing x + 1/2*clipped x r := by
  have h₁ (j : Fin q) (hj : j ∈ (J x)ᶜ) : charge109 x r j = 999/1000 :=
    ite_eq_right (mem_compl.mp hj)
  have h₂ (j : Fin q) (hj : j ∈ J x) : charge109 x r j = 1/2*min 1 (r*(1-R x j j)) :=
    ite_eq_left hj
  rw [←sum_compl_add_sum (J x),sum_congr rfl h₁,sum_congr (s₁:=J x) rfl h₂,
    sum_const,nsmul_eq_mul,←mul_sum,missing,clipped,mul_comm ((J x)ᶜ.card:ℝ)]

private theorem charge_row109 (B : Balanced x) (H : Scale d q ℓ r) (ha : Aligned x)
    (j : Fin q) : charge109 x r j ≤ 1-exp (-(9/10*(r*(1-R x j j)))) := by
  unfold charge109
  split
  · exact coupon_clip109 (mul_nonneg (by linarith only [H.low]) (diag108 B j))
  · next hj =>
      have hδ : 1/100 ≤ 1-R x j j := by
        linarith only [lt_of_not_ge (mt (ha.diagonal j).mpr hj)]
      apply coupon_full109
      linarith only [mul_le_mul H.coupon_rate109 hδ (by norm_num) (by linarith only [H.low])]

theorem Profile.coupon_strong109 (D : Profile x P) (H : Scale d q ℓ r)
    (ha : Aligned x) (a : Cell q) (hp : 0 < cell x a) (he : a.1 = a.2) (hi : a.1 ∈ J x) :
    999/1000*missing x + 1/2*clipped x r ≤
      Coupon x P a + 1/2*min 1 (r*(1-R x a.1 a.1)) + r*(1-R x a.1 a.1) +
      15*d*hsrc x P a := by
  have hv := freq_law (D.law a hp) D.len
  have ht : Law (tilted x P a) := tilt_law hv (D.positive_ref hp)
  have h := sum_le_sum (s:=univ.erase a.1) fun j hj =>
    (charge_row109 D.bal H ha j).trans (coupon_row109 D.bal H he ht (mem_erase.mp hj).1)
  have hc : (∑ j ∈ univ.erase a.1, R x j a.1) = 1-R x a.1 a.1 := by
    rw [sum_erase_eq_sub (mem_univ _)]
    unfold R
    rw [←mul_sum,D.bal.col,mul_div_cancel₀ _ H.qp.ne']
  have hh : (∑ j ∈ univ.erase a.1, rowHell109 (tilted x P a) (ref x a) j)
      ≤ 3/2*hsrc x P a := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun j _ _ => rowHell109_nn _ _ j)).trans ?_
    rw [rowHell109_total]
    exact tilt_hell_sharp hv (ref_law D.bal a) (D.positive_ref hp)
  have hself : charge109 x r a.1 = 1/2*min 1 (r*(1-R x a.1 a.1)) := ite_eq_left hi
  rw [sum_erase_eq_sub (mem_univ a.1),charge_total109,hself,sum_add_distrib,
    sum_add_distrib,←mul_sum,←mul_sum,hc] at h
  unfold Coupon couponSum
  linarith only [h,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d)]

theorem Profile.coupon109 (D : Profile x P) (H : Scale d q ℓ r) (ha : Aligned x)
    (a : Cell q) (hp : 0 < cell x a) (hs : a ∈ sources108 x P) :
    999/1000*missing x + 1/2*clipped x r ≤ Coupon x P a +
      min 1 (r*(1-R x a.1 a.1)) + r*(1-R x a.1 a.1) + 40*d*hsrc x P a := by
  obtain ⟨he,hi,_,_⟩ := (mem_sources108 a).mp hs
  have hm : 0 ≤ min 1 (r*(1-R x a.1 a.1)) :=
    le_min zero_le_one (mul_nonneg (by linarith only [H.low]) (diag108 D.bal a.1))
  have hh : 0 ≤ (d:ℝ)*hsrc x P a := mul_nonneg (Nat.cast_nonneg _) (hell_nonneg _ _)
  linarith only [D.coupon_strong109 H ha a hp he hi,hm,hh]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.coupon_strong109
#print axioms PaperB.Overlap107.Profile.coupon109
