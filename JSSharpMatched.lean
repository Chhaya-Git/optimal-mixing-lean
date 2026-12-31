module
public import JSUpperRange

@[expose] public section

/-!
Entropy on a matched row. Compare with Matched107. Near a point mass
we take the off-diagonal tangent at exp(2)/q² so the additive cost is
at most 8/q. For larger deficits the tangent of Matched107 suffices.
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Sharp
open Real Finset
set_option maxHeartbeats 1500000
variable {q : ℕ}

theorem matched_small (hq : 0 < (q:ℝ)) (u : Fin q → ℝ) (hn : ∀ j, 0 ≤ u j)
    (hs : ∑ j, u j = 1) (i : Fin q) :
    (2-2*log q) * (1-u i) - 8/(q:ℝ) ≤ ∑ j, u j * log (u j) := by
  let y := exp 2 / (q:ℝ)^2
  have hy : 0 < y := by unfold y; positivity
  have ly : log y = 2-2*log q := by
    unfold y
    rw [log_div (by positivity) (by positivity),log_exp,log_pow]
    norm_num
  have fee : (((univ.erase i).card):ℝ) * y ≤ 8 / q := by
    have he : exp 2 ≤ 8 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      have h : exp 1 ≤ 11/4 := by linarith only [exp_one_lt_d9]
      exact (mul_self_le_mul_self (exp_pos _).le h).trans (by norm_num)
    have h : (((univ.erase i).card):ℝ) ≤ q := by
      exact_mod_cast (card_erase_le (s:=univ) (a:=i)).trans (by simp)
    refine (mul_le_mul_of_nonneg_right h hy.le).trans ?_
    unfold y
    field_simp
    exact he
  have main := matched_tangent (hn i) (show (0:ℝ) < 1 from zero_lt_one)
  rw [log_one] at main
  have rest := sum_le_sum (s:=univ.erase i) fun j _ => matched_tangent (hn j) hy
  have hsum : (∑ j ∈ univ.erase i, u j) = 1-u i :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ i)).trans hs)
  rw [sum_sub_distrib,←sum_mul,hsum,ly,sum_const,nsmul_eq_mul] at rest
  rw [← sum_erase_add _ _ (mem_univ i)]
  linarith only [main,rest,fee]

theorem matched_dev (hp : 0 < (q:ℝ)) (u : Fin q → ℝ) (hn : ∀ j, 0 ≤ u j)
    (hs : ∑ j, u j = 1) (i : Fin q) :
    (∑ j, (u j - 1/q)^2) ≤ 1 - 1/q - 2 * (1-u i) * u i := by
  have hsum : (∑ j ∈ univ.erase i, u j) = 1-u i :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ i)).trans hs)
  have hrest : (∑ j ∈ univ.erase i, (u j)^2) ≤ (1-u i)^2 := by
    conv_rhs => rw [sq,←hsum]
    rw [sum_mul]
    exact sum_le_sum fun j hj => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) hj) (hn j)
  have hdev : (∑ j, (u j - 1/q)^2) = (∑ j, (u j)^2) - 1/q := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ←sum_mul, ←mul_sum, hs,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  rw [hdev,← sum_erase_add _ _ (mem_univ i)]
  linarith only [hrest]

theorem matched_row (hq : (100:ℝ) ≤ q) (hl : 10000 ≤ log (q:ℝ))
    (u : Fin q → ℝ) (hn : ∀ j, 0 ≤ u j)
    (hs : ∑ j, u j = 1) (i : Fin q) (hi : 99/100 ≤ u i) :
    ((q:ℝ)*log q/((q:ℝ)-1) - 16/(q:ℝ)) * (∑ j, (u j - 1/q)^2) +
      (1-u i) ≤ log q + ∑ j, u j * log (u j) := by
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  have hQ : 0 < (q:ℝ)-1 := by linarith only [hq]
  have hL : 0 ≤ log (q:ℝ) := by linarith only [hl]
  have hy : 0 ≤ 1-u i :=
    sub_nonneg.mpr ((single_le_sum (fun j _ => hn j) (mem_univ i)).trans_eq hs)
  have hA : log q ≤ (q:ℝ)*log q/((q:ℝ)-1) := by
    rw [le_div_iff₀ hQ]
    linarith only [hL]
  have hB := mul_le_mul_of_nonneg_left (matched_dev hp u hn hs i) (hL.trans hA)
  have he : (q:ℝ)*log q/((q:ℝ)-1) * (1-1/(q:ℝ)) = log q := by field_simp
  have hC : (q:ℝ)*log q/((q:ℝ)-1) * (∑ j, (u j - 1/q)^2) +
      2*log q * (1-u i)*u i ≤ log q := by
    linarith only [hB,he,mul_le_mul_of_nonneg_right hA (mul_nonneg hy (hn i))]
  have hD := mul_le_mul_of_nonneg_left (matched_size hq u hn hs i hi).1
    (show 0 ≤ 16/(q:ℝ) by positivity)
  rcases le_or_gt (2*log q * (1-u i)) 1 with hy'|hy'
  · rw [show 16/(q:ℝ) * (1/2) = 8/(q:ℝ) by ring] at hD
    linarith only [hC,hD,matched_small hp u hn hs i,mul_le_mul_of_nonneg_right hy' hy]
  have ht : 1/√(q:ℝ) ≤ 1/10 := one_div_le_one_div_of_le (by norm_num)
    ((Real.le_sqrt (by norm_num) hp.le).mpr (by linarith only [hq]))
  have hh := mul_le_mul_of_nonneg_left hi (mul_nonneg hL hy)
  linarith only [hC,hD,matched_entropy hp u hn hs i,hy',ht,hh,hi,
    show 0 ≤ 16/(q:ℝ) by positivity]

end PaperB.Overlap107.Sharp
#print axioms PaperB.Overlap107.Sharp.matched_row
