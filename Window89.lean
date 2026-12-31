module
public import Product88

@[expose] public section

namespace PaperB.Penalty87
open Real

/-- The cutoff in §7 satisfies the numerical requirements of rows_product.
Here ℓ denotes log d and A denotes d/Q. -/
theorem window_h {ℓ A d : ℝ} (hl : 20 ≤ Real.log ℓ) (hl0 : 0 < ℓ)
    (hd : 8*ℓ ≤ d) (ha : ℓ/2 ≤ A) (ha' : A ≤ ℓ) :
    let h := Real.log ℓ / 2
    4 ≤ h ∧ A+h ≤ d/4 ∧ h*Real.exp (4*h/3) ≤ A+h ∧ 200 ≤ A := by
  let x := log ℓ
  have hx : 20 ≤ x := hl
  have he : exp x = ℓ := exp_log hl0
  have hxℓ : x ≤ ℓ := by linarith only [he, add_one_le_exp x]
  -- Three copies of exp(x/9) give at least x.
  have h₁ := add_one_le_exp (x/9)
  have h₃ : 3 ≤ exp (x/9) := by linarith only [h₁, hx]
  have hx₃ : x ≤ exp (x/3) := calc
    x ≤ 3*3*exp (x/9) := by linarith only [h₁]
    _ ≤ exp (x/9)*exp (x/9)*exp (x/9) :=
      mul_le_mul_of_nonneg_right
        (mul_self_le_mul_self (by norm_num) h₃) (exp_pos _).le
    _ = exp (x/3) := by rw [← exp_add, ← exp_add]; congr 1; ring
  have hbig : 400 ≤ ℓ := calc
    400 = (20:ℝ)*20 := by norm_num
    _ ≤ exp (x/3)*exp (x/3) := mul_self_le_mul_self (by norm_num) (hx.trans hx₃)
    _ ≤ exp x := by rw [← exp_add, exp_le_exp]; linarith only [hx]
    _ = ℓ := he
  change 4 ≤ x/2 ∧ A+x/2 ≤ d/4 ∧ x/2*exp (4*(x/2)/3) ≤ A+x/2 ∧ 200 ≤ A
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  calc
    x/2*exp (4*(x/2)/3) ≤ exp (x/3)/2*exp (4*(x/2)/3) :=
      mul_le_mul_of_nonneg_right (by linarith only [hx₃]) (exp_pos _).le
    _ = ℓ/2 := by
      rw [div_mul_eq_mul_div, ← exp_add, show x/3+4*(x/2)/3 = x by ring, he]
    _ ≤ A+x/2 := by linarith only [ha, hx]

/-- Enough required labels remain if the deleted fraction is at most
h/(2A), with A = d/Q and h ≤ A. -/
theorem window_size {Q m d h : ℝ} (hQ : 0 < Q) (hm : m ≤ Q)
    (hA : 0 < d/Q) (hh : h ≤ d/Q)
    (hj : (Q-m)/Q ≤ h/(2*(d/Q))) :
    d ≤ m*(d/Q+h) := by
  have h₁ := (div_le_div_iff₀ hQ (by positivity : 0 < 2*(d/Q))).mp hj
  have h₂ := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hm)
  have h₃ := div_mul_cancel₀ d hQ.ne'
  linarith only [h₁, h₂, h₃]

/-- The near-full active set in §7 has exterior fraction b ≤ C₀/ℓ.
Its deletion bound therefore suffices when log ℓ ≥ 4 C₀. -/
theorem window_size_from_room {Q m d ℓ b C₀ : ℝ} (hQ : 0 < Q) (hm : m ≤ Q)
    (hl0 : 0 < ℓ) (ha : ℓ/2 ≤ d/Q) (ha' : d/Q ≤ ℓ)
    (hb : 0 ≤ b) (hb' : b ≤ C₀/ℓ) (hc : 4*C₀ ≤ log ℓ)
    (hroom : (Q-m)/Q ≤ 81/100*b) :
    d ≤ m*(d/Q + log ℓ/2) := by
  have hA : 0 < d/Q := by linarith only [hl0, ha]
  have hh : log ℓ/2 ≤ d/Q := by linarith only [ha, log_le_sub_one_of_pos hl0]
  apply window_size hQ hm hA hh
  apply le_trans (show (Q-m)/Q ≤ b by linarith only [hroom, hb])
  apply (le_div_iff₀ (by positivity : 0 < 2*(d/Q))).mpr
  linarith only [mul_le_mul_of_nonneg_left ha' hb, (le_div_iff₀ hl0).mp hb', hc]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.window_h
#print axioms PaperB.Penalty87.window_size
#print axioms PaperB.Penalty87.window_size_from_room
