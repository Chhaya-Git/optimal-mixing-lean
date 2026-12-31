module
public import Band108
public import Cells107
public import Matched107
public import Gibbs107

@[expose] public section

/-! Pay the entropy on a matched row from its missing-column charge. The
tangent points are 1 on the diagonal and exp(-z)/q elsewhere. -/
noncomputable section
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1200000
variable {q : ℕ} {x : Fin q → Fin q → ℝ}

theorem band_lower108 {r ℓ : ℝ} (hl : 10^36 ≤ ℓ)
    (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10) : 99/100*ℓ ≤ r := by
  linarith only [hl,(band_rate108 hl hb).1]

theorem pay_row108 (H : Balanced x) (i : Fin q) (z : ℝ) :
    entropy (R x i) ≤ (log (q:ℝ) + z)*(1-R x i i) + exp (-z) := by
  have hq : 0 < (q:ℝ) := by linarith only [size H]
  have hn (j : Fin q) : 0 ≤ R x i j := mul_nonneg (Nat.cast_nonneg _) (H.nn i j)
  have hs : ∑ j, R x i j = 1 := by
    unfold R
    rw [←mul_sum,H.row,mul_div_cancel₀ _ hq.ne']
  let y := exp (-z) / (q:ℝ)
  have hy : 0 < y := by unfold y; positivity
  have ly : log y = -z - log q := by
    unfold y
    rw [log_div (exp_pos _).ne' hq.ne',log_exp]
  have fee : (((univ.erase i).card):ℝ)*y ≤ exp (-z) := by
    have h : (((univ.erase i).card):ℝ) ≤ q := by
      exact_mod_cast (card_erase_le (s:=univ) (a:=i)).trans (by simp)
    exact (mul_le_mul_of_nonneg_right h hy.le).trans_eq (mul_div_cancel₀ _ hq.ne')
  have main := matched_tangent (hn i) (show (0:ℝ) < 1 from zero_lt_one)
  rw [log_one] at main
  have rest := sum_le_sum (s:=univ.erase i) fun j _ => matched_tangent (hn j) hy
  have hsum : (∑ j ∈ univ.erase i, R x i j) = 1-R x i i :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ i)).trans hs)
  rw [sum_sub_distrib,←sum_mul,hsum,ly,sum_const,nsmul_eq_mul] at rest
  rw [entropy,← sum_erase_add _ _ (mem_univ i)]
  linarith only [main,rest,fee]

theorem matched108 (H : Balanced x) {i : Fin q} (hi : 99/100 ≤ R x i i)
    {ℓ r : ℝ} (hl : 10^36 ≤ ℓ) (hr : 99/100*ℓ ≤ r) (hq : log (q:ℝ) ≤ ℓ) :
    entropy (R x i) ≤ 14/100*ℓ * min 1 (r*(1-R x i i)) + exp (-(12/100)*ℓ^2) := by
  have hℓ : 0 ≤ ℓ := by linarith only [hl]
  have hδ : 0 ≤ 1-R x i i := by
    have hs : ∑ j, R x i j = 1 := by
      unfold R
      rw [←mul_sum,H.row,mul_div_cancel₀ _ (by linarith only [size H] : (q:ℝ) ≠ 0)]
    exact sub_nonneg.mpr ((single_le_sum (f:=R x i)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (H.nn i j)) (mem_univ i)).trans_eq hs)
  rcases le_total 1 (r*(1-R x i i)) with h | h
  · rw [min_eq_left h]
    have hc := pay_row108 H i 0
    rw [neg_zero,exp_zero,add_zero] at hc
    linarith only [hc,hl, mul_le_mul_of_nonneg_right hq hδ,
      mul_le_mul_of_nonneg_left hi hℓ, exp_pos (-(12/100)*ℓ^2)]
  · rw [min_eq_right h,←mul_assoc,neg_mul]
    have hc : log (q:ℝ) + 12/100*ℓ^2 ≤ 14/100*ℓ*r := by
      linarith only [hq, hℓ, mul_le_mul_of_nonneg_left hr hℓ,
        mul_le_mul_of_nonneg_left hl hℓ]
    exact (pay_row108 H i (12/100*ℓ^2)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hc hδ) _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.band_lower108
#print axioms PaperB.Overlap107.pay_row108
#print axioms PaperB.Overlap107.matched108
