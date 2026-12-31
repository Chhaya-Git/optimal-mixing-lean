module
public import Retain107
public import TiltScale107
public import Near107

@[expose] public section

/-! An explicit comparison to the main term using ε=q^(-1/8).
Summing against the source frequencies costs a single mean Hellinger error. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ} {a : Cell q}
    {r ε : ℝ} {v : Cell q → ℝ}

theorem retained_factor (H : Balanced x) (hq : 0 < (q:ℝ)) (hr : 300 ≤ r)
    (hε : 4/(q:ℝ) ≤ ε) (hscale : r * ε ≤ 1) :
    exp (3*r*ε)*((1+1000/(q:ℝ))*star x) ≤ star x + 108*r*ε*dev x := by
  have he : 0 ≤ ε := le_trans (by positivity) hε
  have ht : 0 ≤ 3*r*ε := mul_nonneg (by linarith) he
  have h₁ : 1000/(q:ℝ) ≤ r*ε := by
    rw [show 1000/(q:ℝ) = 250*(4/(q:ℝ)) by ring]
    linarith only [hε,he,mul_le_mul_of_nonneg_right hr he]
  let A := exp (3*r*ε)*(1+1000/(q:ℝ))
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_exp_iff.mpr ht) (le_add_of_nonneg_right (by positivity))
  have h₂ : exp (3*r*ε) ≤ 27 := by
    refine (exp_le_exp.mpr (by linarith only [hscale] : 3*r*ε ≤ 3)).trans ?_
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le (by linarith only [exp_one_lt_d9] : exp 1 ≤ 3)
      3).trans_eq (by norm_num : (3:ℝ)^3 = 27)
  have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp (-(3*r*ε))) (exp_pos (3*r*ε)).le
  rw [←exp_add,neg_add_cancel,exp_zero] at h₃
  have hb : A-1 ≤ 108*r*ε := by
    unfold A
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂ ht,
      mul_le_mul_of_nonneg_left h₁ (exp_pos (3*r*ε)).le]
  have hs : star x ≤ dev x :=
    sub_le_self _ (mul_nonneg (by norm_num) (loss_nn H))
  rw [← mul_assoc]
  change A*star x ≤ _
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right hb (dev_nn x)]

theorem retained_scaled (H : Balanced x) (hq : (100:ℝ)^8 ≤ q) (hr : 300 ≤ r)
    (hd : (d:ℝ) = r*q) (hu : r ≤ 2*log q)
    (hdiag : ∀ i ∈ J x, 99/100 ≤ R x i i)
    (hv : Law v) (hs : ∀ b, 0 < v b → 0 < ref x a b)
    (D : Finset (Cell q))
    (hD : ∀ b ∈ D, GoodCell (tilt v (ref x a)) ((q:ℝ)^(-(1/8):ℝ)) b) :
    (∑ b ∈ D, keepExp d (tilt v (ref x a)) b) ≤
      exp (-r)*(star x + 108*r*(q:ℝ)^(-(1/8):ℝ)*dev x) +
      144*exp (-r)*(q:ℝ)^(5/4:ℝ)*hell v (ref x a) := by
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  obtain ⟨hε,hsmall⟩ := tilt_threshold hq
  have hk := tilt_rate hq hu
  refine (retained_exp H (by linarith only [hq]) hr hd hε hsmall hk hdiag hv hs D hD).trans
    (add_le_add ?_ (tilt_price hp (hell_nonneg _ _) (by positivity)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (retained_factor H hp hr hε hk) (exp_pos _).le

variable {P : Cell q → (Fin d → Cell q) → ℝ}

theorem Profile.retained_mean (F : Profile x P) (hq : (100:ℝ)^8 ≤ q) (hr : 300 ≤ r)
    (hd : (d:ℝ) = r*q) (hu : r ≤ 2*log q)
    (hdiag : ∀ i ∈ J x, 99/100 ≤ R x i i)
    (D : Cell q → Finset (Cell q))
    (hD : ∀ a, 0 < cell x a → ∀ b ∈ D a,
      GoodCell (tilt (freq (P a)) (ref x a)) ((q:ℝ)^(-(1/8):ℝ)) b) :
    (∑ a, cell x a * ∑ b ∈ D a, keepExp d (tilt (freq (P a)) (ref x a)) b) ≤
      exp (-r)*(star x + 108*r*(q:ℝ)^(-(1/8):ℝ)*dev x) +
      144*exp (-r)*(q:ℝ)^(5/4:ℝ)*hbar x P := by
  let m := exp (-r)*(star x + 108*r*(q:ℝ)^(-(1/8):ℝ)*dev x)
  let c := 144*exp (-r)*(q:ℝ)^(5/4:ℝ)
  have h (a : Cell q) : cell x a * (∑ b ∈ D a,
        keepExp d (tilt (freq (P a)) (ref x a)) b) ≤
      cell x a * m + c * (cell x a * hell (freq (P a)) (ref x a)) := by
    rcases ((cell_law F.bal).nn a).eq_or_lt with ha|ha
    · simp [←ha]
    rw [mul_left_comm c,←mul_add]
    exact mul_le_mul_of_nonneg_left
      (retained_scaled F.bal hq hr hd hu hdiag (freq_law (F.law a ha) F.len)
        (F.positive_ref ha) (D a) (hD a ha)) ha.le
  refine (sum_le_sum (s:=univ) fun a _ => h a).trans_eq ?_
  rw [sum_add_distrib,←sum_mul,(cell_law F.bal).total,one_mul,←mul_sum]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.retained_factor
#print axioms PaperB.Overlap107.retained_scaled
#print axioms PaperB.Overlap107.Profile.retained_mean
