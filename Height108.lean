module
public import Exact108
public import Equal108
public import Pay108
public import Power108
public import Align107

@[expose] public section

/-! Bound the mean square-root discrepancy using the exact covering
correction. Paying exp(-log q) on every row costs one in total. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1400000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ}

theorem height_rows108 (H : Balanced x) {ℓ : ℝ} (hl : 1 ≤ ℓ) (hq : log (q:ℝ) ≤ ℓ) :
    (∑ i, entropy (R x i)) ≤
      2*ℓ*(((J x)ᶜ.card:ℝ) + (∑ i ∈ J x, (1-R x i i)) + 1) := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have hn (i : Fin q) : 0 ≤ 1-R x i i := by
    have hs : ∑ j, R x i j = 1 := by
      unfold R
      rw [←mul_sum,H.row,mul_div_cancel₀ _ hp.ne']
    exact sub_nonneg.mpr ((single_le_sum (f:=R x i)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (H.nn i j)) (mem_univ i)).trans_eq hs)
  have hc : (∑ i ∈ (J x)ᶜ, (1-R x i i)) ≤ ((J x)ᶜ.card:ℝ) := by
    have h := sum_le_sum (s:=(J x)ᶜ) (f:=fun i => 1-R x i i) (g:=fun _ => (1:ℝ))
      fun i _ => sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (H.nn i i))
    simpa using h
  have h := sum_le_sum (s:=univ) fun i _ => pay_row108 H i (log (q:ℝ))
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    exp_neg,exp_log hp,mul_inv_cancel₀ hp.ne'] at h
  have hk := mul_le_mul_of_nonneg_right (add_le_add hq hq)
    (sum_nonneg (s:=univ) (fun i _ => hn i))
  rw [←sum_add_sum_compl (J x) (fun i => 1-R x i i)] at hk h
  linarith only [h,hk,hl,mul_le_mul_of_nonneg_left hc (by linarith only [hl] : 0 ≤ ℓ)]

theorem Profile.hbar108 (D : Profile x P) {ℓ r : ℝ} (H : Scale d q ℓ r)
    (hr : 99/100*ℓ ≤ r) (_ha : Aligned x) (hs : 0 ≤ Draw84.rate d q)
    (hc : 2*Draw84.rate d q ≤ phi x P) :
    hbar x P ≤ 100 * (((J x)ᶜ.card:ℝ) + (∑ i ∈ J x, (1-R x i i)) + 1) / (q:ℝ)^2 := by
  -- The estimate is valid even before matching the large entries to the diagonal.
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hrow := height_rows108 D.bal H.lp H.loghi
  have hn : 0 ≤ r/2 := by linarith only [H.low]
  have hw := sum_le_sum (s:=univ) fun i _ =>
    sub_le_self (entropy (R x i)) (mul_nonneg hn (row_deficit_nn D.bal i))
  have h₁ : (d:ℝ)/2 * hbar x P ≤ 1/(q:ℝ) * (∑ i, entropy (R x i)) := by
    linarith only [hs,hc,D.exact_rate H.eqn,D.hit_log_nonpos,
      mul_le_mul_of_nonneg_left hw (show 0 ≤ 1/(q:ℝ) by positivity)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  rw [←mul_assoc (q:ℝ) (1/q) _,mul_div_cancel₀ _ hp.ne',one_mul,H.eqn] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hr
    (mul_nonneg (sq_nonneg (q:ℝ)) D.hbar_nonneg)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hℓ
  linarith only [h₂,hrow,h₃,mul_nonneg hℓ.le (mul_nonneg (sq_nonneg (q:ℝ)) D.hbar_nonneg)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.height_rows108
#print axioms PaperB.Overlap107.Profile.hbar108
