module
public import Main153

@[expose] public section
noncomputable section
-- Power108
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

structure WideScale (d q : ℕ) (ℓ r : ℝ) : Prop where
  big : 10^36 ≤ ℓ
  many : (100:ℝ)^8 ≤ q
  low : 300 ≤ r
  eqn : (d:ℝ) = r*q
  high : r ≤ ℓ
  loglo : ℓ/2 ≤ log (q:ℝ)
  loghi : log (q:ℝ) ≤ ℓ

  upper : (q:ℝ)*exp (-r) ≤ 4*ℓ

namespace WideScale

variable {ℓ r : ℝ} (H : WideScale d q ℓ r)

include H

theorem qp : 0 < (q:ℝ) := by linarith only [H.many]

theorem lp : 1 ≤ ℓ := by linarith only [H.big]

theorem dp : 300*(q:ℝ) ≤ d := by rw [H.eqn]; exact mul_le_mul_of_nonneg_right H.low H.qp.le

theorem tol_bounds : 0 < tol q ∧ tol q ≤ 1 ∧ 1/√q ≤ tol q ∧ 1/(q:ℝ) ≤ tol q := by
  have hq : 1 ≤ (q:ℝ) := by linarith only [H.many]
  have hp := H.qp
  have hs : 1/√q ≤ tol q := by
    rw [one_div,Real.sqrt_eq_rpow,←Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)
  have hx : √q ≤ (q:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hp.le,by nlinarith only [hq]⟩
  unfold tol
  exact ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num),hs,
    (one_div_le_one_div_of_le (by positivity) hx).trans hs⟩

end WideScale

end PaperB.Overlap107

-- Budget108
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

namespace WideScale

variable {ℓ r : ℝ} (H : WideScale d q ℓ r)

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

end WideScale

variable {ℓ r : ℝ}

theorem Profile.coarse108_wide (D : Profile x P) (H : WideScale d q ℓ r)
    (hdiag : ∀ i ∈ J x, 99/100 ≤ R x i i) (hs : 0 ≤ Draw84.rate d q)
    (hk : CoverInput x P) : Coarse x P ((q:ℝ)*exp (-r)) (errS q r) := by
  have hp := H.qp
  have ht := H.tol_bounds.1
  exact D.coarse_of_keep H.many H.low H.eqn (by linarith only [H.loglo,H.high])
    hdiag ht.le (by positivity) (by positivity) (H.cut hs) H.price hk
    (D.residual_bound (by linarith only [H.many]) ht.le (sqrt_nonneg _)) H.rest

end PaperB.Overlap107

-- Fine108
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

namespace WideScale

variable {ℓ r : ℝ} (H : WideScale d q ℓ r)

include H

theorem err : errS q r ≤ 10000 * ℓ^2 * tol q := by
  obtain ⟨ht,h1,h2,_⟩ := H.tol_bounds
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hr : 0 < r := by linarith only [H.low]
  have he : errS q r = (q:ℝ)*exp (-r)*(tol q + (1+tol q)*108*r*tol q) +
      3416*tol q + 2000*(1/√q) := by
    have htq : √q/(q:ℝ) = 1/√q := by
      rw [div_eq_div_iff hp.ne' (by positivity),←sq,sq_sqrt hp.le,one_mul]
    rw [← htq]
    unfold errS devPrice resS tol
    field_simp
    ring
  rw [he]
  have ha : tol q + (1+tol q)*108*r*tol q ≤ 217*ℓ*tol q := by
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ r * tol q by positivity),
      mul_le_mul_of_nonneg_right H.high ht.le,mul_le_mul_of_nonneg_right H.lp ht.le]
  have hb := mul_le_mul H.upper ha (by positivity) (by positivity)
  have hc := mul_le_mul_of_nonneg_right (show 1 ≤ ℓ^2 by nlinarith only [H.lp]) ht.le
  linarith only [hb,h2,hc,ht]

theorem tangent : (d:ℝ)*q/(2*((q:ℝ)-1)^2) ≤ r/2 + 2*r*(1/(q:ℝ)) := by
  have hp := H.qp
  have hm : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have hr : 0 < r := by linarith only [H.low]
  have hh : (q:ℝ)^3 ≤ q*((q:ℝ)-1)^2 + 4*((q:ℝ)-1)^2 := by
    nlinarith only [H.many]
  rw [H.eqn]
  field_simp
  nlinarith only [hh,mul_le_mul_of_nonneg_left hh hr.le]

end WideScale

end PaperB.Overlap107

-- Flat108
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {τ θ g B r e f ℓ C M : ℝ} {Z : Cell q → ℝ}

theorem WideScale.third (H : WideScale d q ℓ r) :
    (d:ℝ)/4 + resH q (tol q) (√q) ≤ (d:ℝ)/3 := by
  have hp := H.qp
  unfold resH
  rw [mul_div_cancel_right₀ _ (show √q ≠ 0 by positivity)]
  linarith only [H.dp,H.many,mul_le_mul_of_nonneg_right H.tol_bounds.2.1 hp.le]

theorem Profile.flat_bound_wide (D : Profile x P) (H : WideScale d q ℓ r)
    (hs : 0 ≤ Draw84.rate d q) (hz : dev x = 0) (hk : CoverInput x P) :
    phi x P - 2*Draw84.rate d q ≤ -((d:ℝ)/6)*hbar x P ∧
    0 ≤ info x ∧ correction x P ≤ (d:ℝ)/3 * hbar x P := by
  have hp := H.qp
  have ht := H.tol_bounds.1
  have ha := flat_aligned D.bal hz
  have hc := D.price_of_keep H.many H.low H.eqn (by linarith only [H.loglo,H.high])
    (fun i hi => (ha.diagonal i).mp hi) ht.le (by positivity) (by positivity)
    (H.cut hs) H.price hk
  have hb := D.residual_bound (by linarith only [H.many]) ht.le (sqrt_nonneg q)
  have hu := mul_le_mul_of_nonneg_right H.third D.hbar_nonneg
  have hw := mul_le_mul_of_nonneg_left (star_le D.bal) (exp_pos (-r)).le
  have hi := row_overlap D.bal (by linarith only [H.many]) (by linarith only [H.loglo,H.big])
  have hd := D.linear
  rw [hz,zero_div,mul_zero,zero_add] at hi
  have hi' : 0 ≤ info x := le_trans (by positivity) hi
  rw [hz,zero_div,mul_zero] at hd
  rw [hz,mul_zero] at hc hb hw
  exact ⟨by linarith only [hi',hd,hc,hb,hu,hw],hi',by linarith only [hc,hb,hu,hw]⟩

end PaperB.Overlap107

-- Main108
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1500000

variable {q d : ℕ} {x : Fin q → Fin q → ℝ}

variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

theorem Profile.flat_unique_wide (D : Profile x P) (H : WideScale d q ℓ r)
    (hs : 0 ≤ Draw84.rate d q) (hz : dev x = 0) (hk : CoverInput x P)
    (hc : 2*Draw84.rate d q ≤ phi x P) :
    phi x P = 2*Draw84.rate d q ∧ Independent x P := by
  obtain ⟨ht,hi,hu⟩ := D.flat_bound_wide H hs hz hk
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr D.len
  have hh : hbar x P = 0 := by
    by_contra h
    have hp := mul_pos hd (D.hbar_nonneg.lt_of_ne (Ne.symm h))
    linarith only [ht,hc,hp]
  rw [hh,mul_zero] at hu ht
  refine ⟨by linarith only [ht,hc], dev_zero108 D.bal hz, D.zero_freq108 hz hh,?_⟩
  intro a
  have ha : 0 < cell x a := by
    have hq := H.qp
    rw [cell,dev_zero108 D.bal hz]
    positivity
  have hv := freq_law (D.law a ha) D.len
  have hp := D.positive_ref ha
  exact D.word_uniform hz hh a
    (word_equality D.len (D.law a ha) (D.support a ha) (tilt_law hv hp) (tilt_pos hv hp)
      (D.tight_word hz hc hi hu a))

end PaperB.Overlap107
