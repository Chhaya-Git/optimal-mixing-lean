module
public import Main116
public import PoissonSeries109

@[expose] public section

/-! Exponential moments of the single-cycle likelihood ratio and its
reciprocal. The reciprocal formula at a loop uses total division in ℝ. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000

def pois125 (a : ℝ) (k : ℕ) : ℝ := exp (-a) * a^k / k.factorial

def ratio125 (a t : ℝ) (k : ℕ) : ℝ := exp (-(a*t)) * (1+t)^k

theorem pois_nn125 {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ pois125 a k := by
  unfold pois125
  positivity

theorem ratio_pos125 (a : ℝ) {t : ℝ} (ht : 0 < 1+t) (k : ℕ) :
    0 < ratio125 a t k := mul_pos (exp_pos _) (pow_pos ht _)

theorem pois_sum125 (a : ℝ) : HasSum (pois125 a) 1 := by
  exact (poisson_one a).congr_fun (fun k => by rw [poissonWt,pois125,mul_div_assoc])

theorem ratio_sum125 (a t : ℝ) :
    HasSum (fun k => pois125 a k * ratio125 a t k) 1 := by
  have h := (poisson_power a (1+t)).mul_right (exp (-(a*t)))
  rw [←exp_add,show a*(1+t-1) + -(a*t) = 0 by ring,exp_zero] at h
  exact h.congr_fun (fun k => by rw [poissonWt,pois125,ratio125]; ring)

theorem square_sum125 (a t : ℝ) :
    HasSum (fun k => pois125 a k * (ratio125 a t k)^2) (exp (a*t^2)) := by
  have h := (poisson_power a ((1+t)^2)).mul_right (exp (-(a*t))^2)
  rw [←exp_nat_mul,←exp_add,show a*((1+t)^2-1) + (↑(2:ℕ):ℝ) * -(a*t) = a*t^2 by
    push_cast; ring] at h
  refine h.congr_fun (fun k => ?_)
  rw [poissonWt,pois125,ratio125,mul_pow,←pow_mul,mul_comm k 2,pow_mul,exp_nat_mul]
  ring

theorem inverse_raw125 (a t : ℝ) :
    HasSum (fun k => pois125 a k / ratio125 a t k)
      (exp (a*((1+t)⁻¹-1)+a*t)) := by
  have h := (poisson_power a (1+t)⁻¹).mul_right (exp (a*t))
  rw [←exp_add] at h
  refine h.congr_fun (fun k => ?_)
  rw [poissonWt,pois125,ratio125,exp_neg (a*t),inv_pow]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem inverse_sum125 (a t : ℝ) (ht : 0 < 1+t) :
    HasSum (fun k => pois125 a k / ratio125 a t k) (exp (a*t^2/(1+t))) := by
  rw [show a*t^2/(1+t) = a*((1+t)⁻¹-1)+a*t by field_simp; ring]
  exact inverse_raw125 a t

theorem inverse_loop125 (a : ℝ) :
    HasSum (fun k => pois125 a k / ratio125 a (-1) k) (exp (-(2*a))) := by
  have h := inverse_raw125 a (-1)
  rw [show a*((1+(-1:ℝ))⁻¹-1)+a*(-1) = -(2*a) by norm_num; ring] at h
  exact h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pois_nn125
#print axioms PaperB.Overlap107.ratio_pos125
#print axioms PaperB.Overlap107.pois_sum125
#print axioms PaperB.Overlap107.ratio_sum125
#print axioms PaperB.Overlap107.square_sum125
#print axioms PaperB.Overlap107.inverse_raw125
#print axioms PaperB.Overlap107.inverse_sum125
#print axioms PaperB.Overlap107.inverse_loop125
