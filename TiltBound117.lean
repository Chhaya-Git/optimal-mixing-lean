module
public import Gibbs107

@[expose] public section

/-! A finite tilted test. Uniformity of the reference on the support of the competing law suffices. The exponential estimate only needs to hold on the reference support. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {A : Type} [Fintype A] {p ν T : A → ℝ} {W η : ℝ}

theorem tilt_bound117 (hp : Law p) (hν : Law ν) (hW : 0 < W)
    (hu : ∀ a, 0 < p a → ν a = 1/W)
    (hz : (∑ a, ν a * T a) = 0)
    (he : ∀ a, 0 < ν a → exp (T a) ≤ 1 + T a + (1+η)*(T a)^2/2) :
    entropy p - log W ≤ -(∑ a, p a*T a) + (1+η)*(∑ a, ν a*(T a)^2)/2 := by
  let w (a : A) := ν a * exp (T a)
  have hw (a : A) : 0 ≤ w a := mul_nonneg (hν.nn _) (exp_pos _).le
  have hs (a : A) (ha : 0 < p a) : 0 < w a := by
    unfold w
    rw [hu a ha]
    positivity
  have hlog (a : A) : p a * log (w a) = p a*T a - p a*log W := by
    rcases (hp.nn a).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul,zero_mul,sub_zero]
    unfold w
    rw [hu a h,log_mul (by positivity) (exp_pos _).ne',log_exp,
      log_div one_ne_zero hW.ne',log_one]
    ring
  have h := (gibbs hp hw hs).trans (log_le_sub_one_of_pos (positive_sum hp hw hs))
  simp only [hlog,sum_sub_distrib,←sum_mul,hp.total,one_mul] at h
  have ha (a : A) : w a ≤ ν a + ν a * T a + (1+η)*(ν a*(T a)^2)/2 := by
    unfold w
    rcases (hν.nn a).eq_or_lt with h|h
    · simp [←h]
    linarith only [mul_le_mul_of_nonneg_left (he a h) h.le]
  have hb := sum_le_sum (s:=univ) (fun a _ => ha a)
  rw [sum_add_distrib,sum_add_distrib,hν.total,hz,←sum_div,←mul_sum] at hb
  linarith only [h,hb]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tilt_bound117
