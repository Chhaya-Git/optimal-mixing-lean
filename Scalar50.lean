module
public import Forms50

@[expose] public section

/-! The product of the two differences of weighted increments pays
for a move derivative up to errors only on changes of rate. -/
noncomputable section
open scoped Classical
open Real
namespace Scalar50
set_option maxHeartbeats 1500000
variable {u v U V : ℝ}

def error (u U v h : ℝ) := if u = U then 0 else u^3 * v * h^2

lemma nn (hu : 0 ≤ u) (hv : 0 ≤ v) (U h : ℝ) : 0 ≤ error u U v h := by
  unfold error; split_ifs <;> positivity

lemma diff (hu : 0 < u) (hU : 0 < U) (hv : 0 < v)
    (hu' : U ≤ 2*u) (hx : |U-u| ≤ U*u) (h : ℝ) :
    v * ((U-u)*h)^2 ≤ 2*U * error u U v h := by
  unfold error
  split_ifs with e
  · rw [e, sub_self,zero_mul]; norm_num
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hsq
  calc
    _ ≤ v * ((U*u)^2 * h^2) := by rw [mul_pow]; gcongr
    _ = U * (U * u^2 * v * h^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hu' (by positivity)).trans_eq (by ring)

lemma sqrt_diff (hu : 0 < u) (hU : 0 < U) :
    U * (√U - √u)^2 ≤ (U-u)^2 := by
  have a := Real.sq_sqrt hU.le
  have b := Real.sq_sqrt hu.le
  have h : U ≤ (√U + √u)^2 := by
    nlinarith [Real.sqrt_nonneg U,Real.sqrt_nonneg u]
  refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow, ← sq_sub_sq, a,b]

lemma move (hu : 0 < u) (hU : 0 < U) (hv : 0 < v)
    (hu' : U ≤ 2*u) (hv' : v ≤ 2*V) (hx : |U-u| ≤ U*u) (h k : ℝ) :
    v * (√U * k - √u * h)^2 ≤ 4 * U * V * (k-h)^2 + 4 * error u U v h := by
  have he := diff hu hU hv hu' hx h
  have hes : v * ((√U - √u) * h)^2 ≤ 2 * error u U v h := by
    apply le_of_mul_le_mul_left _ hU
    linarith only [he, mul_le_mul_of_nonneg_right (sqrt_diff hu hU)
      (show 0 ≤ v*h^2 by positivity)]
  have hm : (√U * k - √u * h)^2 ≤
      2 * U * (k-h)^2 + 2 * ((√U - √u) * h)^2 := by
    have eq : √U * k - √u * h = √U * (k-h) + (√U - √u) * h := by ring
    rw [eq]
    have h1 : (√U * (k-h))^2 = U * (k-h)^2 := by rw [mul_pow,Real.sq_sqrt hU.le]
    linarith only [h1,sq_nonneg (√U * (k-h) - (√U - √u) * h)]
  linarith only [mul_le_mul_of_nonneg_left hm hv.le, hes,
    mul_le_mul_of_nonneg_right hv' (show 0 ≤ U * (k-h)^2 by positivity)]

/-- The scalar estimate for a square. Here h,k are the parallel
horizontal increments and p,m the parallel vertical increments. -/
theorem four (hu : 0 < u) (hU : 0 < U) (hv : 0 < v) (hV : 0 < V)
    (hu' : U ≤ 2*u) (hv' : V ≤ 2*v) (hv'' : v ≤ 2*V)
    (hx : |U-u| ≤ U*u) (hy : |V-v| ≤ V*v)
    {h k p m : ℝ} (delta : k-h = m-p) :
    v * (√U * k - √u * h)^2 / 8 ≤
      (U*k-u*h)*(V*m-v*p) + 5/2 * error u U v h + 2 * error v V u p := by
  have hx' : V * ((U-u)*h)^2 ≤ 4*U * error u U v h := by
    linarith only [diff hu hU hv hu' hx h,
      mul_le_mul_of_nonneg_right hv' (sq_nonneg ((U-u)*h))]
  have hy' : U * ((V-v)*p)^2 ≤ 4*V * error v V u p := by
    linarith only [diff hv hV hu hv' hy p,
      mul_le_mul_of_nonneg_right hu' (sq_nonneg ((V-v)*p))]
  have hcross : U*V*(k-h)^2/2 ≤
      (U*k-u*h)*(V*m-v*p) + 2 * error u U v h + 2 * error v V u p := by
    apply le_of_mul_le_mul_left _ (mul_pos hU hV)
    rw [show m = k-h+p by linarith]
    linarith only [mul_le_mul_of_nonneg_left hx' hV.le, mul_le_mul_of_nonneg_left hy' hU.le,
      sq_nonneg (U*V*(k-h) + V*((U-u)*h) + U*((V-v)*p))]
  linarith only [hcross, move hu hU hv hu' hv'' hx h k]

end Scalar50
#print axioms Scalar50.four
