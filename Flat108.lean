module
public import Column108
public import Zero108

@[expose] public section

/-! At independence keep the strictly negative coefficient of the mean
squared Hellinger distance. This requires retaining the source budget
from the proof of coarse_of_keep, before the final absorption. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {τ θ g B r e f ℓ C M : ℝ} {Z : Cell q → ℝ}

theorem Profile.price_of_keep (D : Profile x P) (hq : (100:ℝ)^8 ≤ q) (hr : 300 ≤ r)
    (hd : (d:ℝ) = r*q) (hu : r ≤ 2*log q)
    (hdiag : ∀ i ∈ J x, 99/100 ≤ R x i i)
    (hθ : 0 ≤ θ) (hg : 0 ≤ g) (hb : 0 ≤ B)
    (hc : -2*log (Draw84.p d (q-1)) ≤ B*τ)
    (hprice : hellPrice q r θ g ≤ B) (hkeep : Keep x P τ θ g Z)
    : correction x P ≤ exp (-r)*star x + devPrice q r θ g*dev x +
        B*hbar x P + residual x P τ Z := by
  apply D.average_gain
  intro a ha
  have hv := freq_law (D.law a ha) D.len
  have hs := D.positive_ref ha
  have hq' : (200:ℝ) ≤ q := by linarith only [hq]
  by_cases hh : hsrc x P a < τ
  · rw [ite_eq_left hh]
    obtain ⟨T,ht,he⟩ := hkeep a ha hh
    have h₁ := retained_scaled D.bal hq hr hd hu hdiag hv hs T ht
    have h₂ := count_large D.bal hq' a hv hs
    have h₃ := mul_le_mul_of_nonneg_right hprice (hell_nonneg (freq (P a)) (ref x a))
    have h₄ := mul_le_mul_of_nonneg_left (star_le D.bal) (show 0 ≤ exp (-r) * θ by positivity)
    unfold tilted at he
    unfold devPrice hsrc
    unfold hellPrice at h₃
    linarith only [he, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+θ by positivity),
      mul_le_mul_of_nonneg_left h₂ hg,h₃,h₄]
  rw [ite_eq_right hh,add_zero]
  have hd' : 0 ≤ devPrice q r θ g := by
    have hr' : 0 ≤ r := by linarith
    unfold devPrice
    positivity
  exact (D.large ha hb hc (le_of_not_gt hh)).trans (le_add_of_nonneg_left
    (add_nonneg (mul_nonneg (exp_pos _).le (star_nonneg D.bal hq' hdiag)) (mul_nonneg hd' (dev_nn x))))


theorem flat_aligned (B : Balanced x) (hz : dev x = 0) : Aligned x := by
  intro i j h
  have hp : 0 < (q:ℝ) := by linarith only [size B]
  have he : R x i j = 1/(q:ℝ) := by rw [R,dev_zero108 B hz];field_simp
  rw [he] at h
  linarith only [(le_div_iff₀ hp).mp h,size B]

theorem Scale.third (H : Scale d q ℓ r) :
    (d:ℝ)/4 + resH q (tol q) (√q) ≤ (d:ℝ)/3 := by
  have hp := H.qp
  unfold resH
  rw [mul_div_cancel_right₀ _ (show √q ≠ 0 by positivity)]
  linarith only [H.dp,H.many,mul_le_mul_of_nonneg_right H.tol_bounds.2.1 hp.le]

theorem Profile.flat_bound (D : Profile x P) (H : Scale d q ℓ r)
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
#print axioms PaperB.Overlap107.Profile.flat_bound

