module
public import Power108
public import BandSquare108

@[expose] public section

/-! Pay separately for distances above the cutoff and errors below it. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

namespace Scale
variable {ℓ r : ℝ} (H : Scale d q ℓ r)
include H

theorem cut (hs : 0 ≤ Draw84.rate d q) :
    -2*log (Draw84.p d (q-1)) ≤ (d:ℝ)/4*(1/√q) := by
  have hp := H.qp
  have hsqrt : 0 < √q := by positivity
  have hpos : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith only [H.many]))
  have hlog := mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ d/2 by positivity)
    (log_nonpos hpos.le (sub_le_self _ (by positivity)))
  have h := (square_budget H.many H.big H.loglo H.upper).1
  unfold Draw84.rate at hs
  have h₀ : -2*log (Draw84.p d (q-1)) ≤ 75*√q := by
    linarith only [hs,hlog,H.loghi,h,H.lp]
  refine h₀.trans ?_
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hsqrt]
  linarith only [H.dp,sq_sqrt hp.le]

theorem price : hellPrice q r (tol q) (tol q/q) ≤ (d:ℝ)/4 := by
  have hp := H.qp
  have h := (square_budget H.many H.big H.loglo H.upper).2
  have ht := H.tol_bounds.2.1
  have hb := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ exp (-r)*(q:ℝ)^(5/4:ℝ) by positivity)
  unfold hellPrice
  rw [mul_assoc (3400:ℝ) _ _,div_mul_cancel₀ _ hp.ne']
  linarith only [H.dp,H.many,hb,h,ht]

theorem rest : (d:ℝ)/4 + resH q (tol q) (√q) ≤ (d:ℝ)/2 := by
  have hp := H.qp
  unfold resH
  rw [mul_div_cancel_right₀ _ (show √q ≠ 0 by positivity)]
  linarith only [H.dp,H.many,mul_le_mul_of_nonneg_right H.tol_bounds.2.1 hp.le]

end Scale

variable {ℓ r : ℝ}

def errS (q : ℕ) (r : ℝ) :=
  (q:ℝ)*(devPrice q r (tol q) (tol q/q) + resS q (tol q) (√q))

theorem Profile.coarse108 (D : Profile x P) (H : Scale d q ℓ r)
    (hdiag : ∀ i ∈ J x, 99/100 ≤ R x i i) (hs : 0 ≤ Draw84.rate d q)
    (hk : CoverInput x P) : Coarse x P ((q:ℝ)*exp (-r)) (errS q r) := by
  have hp := H.qp
  have ht := H.tol_bounds.1
  exact D.coarse_of_keep H.many H.low H.eqn (by linarith only [H.loglo,H.high])
    hdiag ht.le (by positivity) (by positivity) (H.cut hs) H.price hk
    (D.residual_bound (by linarith only [H.many]) ht.le (sqrt_nonneg _)) H.rest

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.cut
#print axioms PaperB.Overlap107.Scale.price
#print axioms PaperB.Overlap107.Scale.rest
#print axioms PaperB.Overlap107.Profile.coarse108

