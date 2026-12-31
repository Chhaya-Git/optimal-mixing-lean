module
public import Localise107

@[expose] public section

/-! A retained exponential is bounded by the squared deviation, with
a saving on unmatched rows and on the diagonal in matched rows. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q : ℕ} {x : Fin q → Fin q → ℝ} {r u : ℝ}

/-- Two factors give the square. The third factor pays the saving. -/
theorem exp_discount (hr : 300 ≤ r) (hu : 1/100 ≤ u) (hv : u ≤ 1) :
    exp (-r*(1-u)) ≤ u^2 * u ∧
    (u ≤ 99/100 → exp (-r*(1-u)) ≤ u^2 * (1/2)) := by
  have hp : 0 < u := by linarith
  let v := -100*(1-u)
  have he : exp v ≤ u := by
    rw [← le_log_iff_exp_le hp]
    have hl := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at hl
    have hi : u⁻¹ ≤ 100 := by
      rw [←one_div,div_le_iff₀ hp]; linarith
    have ha := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hv)
    rw [mul_sub,mul_one,inv_mul_cancel₀ hp.ne'] at ha
    unfold v
    linarith only [hl,ha]
  have h : exp (-r*(1-u)) ≤ u^2 * exp v := by
    have hl : -r*(1-u) ≤ (v+v)+v := by
      unfold v
      linarith only [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hv)]
    refine (exp_le_exp.mpr hl).trans ?_
    rw [exp_add,exp_add,←sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le he 2) (exp_pos _).le
  refine ⟨h.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)), fun ht => ?_⟩
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← neg_neg v, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    unfold v
    linarith only [ht,add_one_le_exp (-(-100*(1-u)))])

private theorem replace_square (hq : (200:ℝ) ≤ q) (hu : 1/100 ≤ u) :
    u^2 ≤ (1+1000/(q:ℝ))*(u-1/q)^2 := by
  have hp : 0 < (q:ℝ) := by linarith
  have hs := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200) hq
  have hh : 0 ≤ u := by linarith
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ u/2)
    (by linarith only [hu,hs] : u/2 ≤ u-1/q) 2
  have h₂ : 2*u ≤ 1000*(u-1/q)^2 := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hu hh,hh]
  rw [show 1000/(q:ℝ) = 1000*(1/q) by ring]
  linarith only [sq_nonneg (1/(q:ℝ)),mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 1/(q:ℝ))]

private def credit (x : Fin q → Fin q → ℝ) (i j : Fin q) :=
  (R x i j - 1/q)^2 - (1/4) *
    (if i ∈ J x then (if j = i then 1-R x i i else 0) else (R x i j - 1/q)^2)

private theorem credit_matched (H : Balanced x) (hq : (200:ℝ) ≤ q)
    (hd : ∀ i ∈ J x, 99/100 ≤ R x i i) (i j : Fin q) (hi : i ∈ J x) :
    (R x i j - 1/q)^2 * R x i j ≤ credit x i j := by
  have hs : ∑ j, R x i j = 1 := by
    unfold R
    rw [←mul_sum,H.row,mul_div_cancel₀ _ (by linarith only [hq] : (q:ℝ) ≠ 0)]
  have hv : R x i j ≤ 1 :=
    (single_le_sum (f:=R x i) (fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (H.nn i j)) (mem_univ j)).trans_eq hs
  unfold credit
  rw [ite_eq_left hi]
  split
  · rename_i hj
    subst j
    have hz := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200) hq
    have ht : 1/4 ≤ (R x i i - 1/q)^2 :=
      (show (1:ℝ)/4 ≤ (1/2:ℝ)^2 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hz,hd i hi]) 2)
    linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hv)]
  · rw [mul_zero,sub_zero]
    exact mul_le_of_le_one_right (sq_nonneg _) hv

private theorem credit_nn (H : Balanced x) (hq : (200:ℝ) ≤ q)
    (hd : ∀ i ∈ J x, 99/100 ≤ R x i i) (i j : Fin q) : 0 ≤ credit x i j := by
  by_cases hi : i ∈ J x
  · exact (mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (H.nn i j))).trans
      (credit_matched H hq hd i j hi)
  unfold credit
  rw [ite_eq_right hi]
  linarith only [sq_nonneg (R x i j - 1/q)]

private theorem credit_bound (H : Balanced x) (hq : (200:ℝ) ≤ q) (hr : 300 ≤ r)
    (hd : ∀ i ∈ J x, 99/100 ≤ R x i i) (i j : Fin q) (hu : 1/100 ≤ R x i j) :
    exp (-r*(1-R x i j)) ≤ (1+1000/(q:ℝ))*credit x i j := by
  have hs : ∑ j, R x i j = 1 := by
    unfold R
    rw [←mul_sum,H.row,mul_div_cancel₀ _ (by linarith only [hq] : (q:ℝ) ≠ 0)]
  have hv : R x i j ≤ 1 :=
    (single_le_sum (f:=R x i) (fun j _ => mul_nonneg (Nat.cast_nonneg _)
      (H.nn i j)) (mem_univ j)).trans_eq hs
  obtain ⟨h₁,h₂⟩ := exp_discount hr hu hv
  have hb := replace_square hq hu
  by_cases hi : i ∈ J x
  · refine (h₁.trans (mul_le_mul_of_nonneg_right hb (by linarith only [hu]))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (credit_matched H hq hd i j hi) (by positivity)
  have ht : R x i j ≤ 99/100 :=
    (lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _,⟨j,h⟩⟩)).le
  refine ((h₂ ht).trans (mul_le_mul_of_nonneg_right hb (by norm_num))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold credit
  rw [ite_eq_right hi]
  linarith only [sq_nonneg (R x i j - 1/q)]

private theorem credit_sum (x : Fin q → Fin q → ℝ) :
    (∑ i, ∑ j, credit x i j) = dev x - 1/4 *
      ((∑ i ∈ (J x)ᶜ, rowS x i) + ∑ i ∈ J x, (1-R x i i)) := by
  have h (i : Fin q) :
      (∑ j, if i ∈ J x then (if j = i then 1-R x i i else 0)
        else (R x i j - 1/q)^2) =
      (if i ∈ (J x)ᶜ then rowS x i else 0) + (if i ∈ J x then 1-R x i i else 0) := by
    by_cases hi : i ∈ J x <;> simp [hi,rowS]
  simp only [credit,sum_sub_distrib,←mul_sum,h,sum_add_distrib,Fintype.sum_ite_mem]
  rfl

theorem cell_exp (H : Balanced x) (hq : (200:ℝ) ≤ q) (hr : 300 ≤ r)
    (hd : ∀ i ∈ J x, 99/100 ≤ R x i i) (D : Finset (Fin q × Fin q))
    (hD : ∀ p ∈ D, 1/100 ≤ R x p.1 p.2) :
    (∑ p ∈ D, exp (-r*(1-R x p.1 p.2))) ≤
    (1+1000/(q:ℝ))*(dev x - 1/4 *
      ((∑ i ∈ (J x)ᶜ, rowS x i) + ∑ i ∈ J x, (1-R x i i))) := by
  refine (sum_le_sum (s:=D) fun p hp => credit_bound H hq hr hd _ _ (hD p hp)).trans ?_
  rw [←mul_sum,←credit_sum,←Fintype.sum_prod_type (fun p : Fin q × Fin q => credit x p.1 p.2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (fun p _ _ => credit_nn H hq hd p.1 p.2)) (by positivity)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.exp_discount
#print axioms PaperB.Overlap107.cell_exp
