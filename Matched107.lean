module
public import Overlap107

@[expose] public section

/-! Entropy of a matched row. Use the tangent to x log x at 1 for the
matched entry and at q^(-3/2) for each other entry. The sum of the
constant terms on the other entries costs at most 1 / sqrt q. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1200000

theorem matched_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (1 + log y) - y ≤ x * log x := by
  rcases hx.eq_or_lt with hx | hx
  · rw [←hx]
    linarith only [hy]
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at h'
  linarith only [h']

variable {q : ℕ}

theorem matched_entropy (hq : 0 < (q:ℝ)) (u : Fin q → ℝ) (hn : ∀ j, 0 ≤ u j)
    (hs : ∑ j, u j = 1) (i : Fin q) :
    -(3/2) * (1-u i) * log q - 1 / Real.sqrt q ≤ ∑ j, u j * log (u j) := by
  let y := 1 / ((q:ℝ) * Real.sqrt q)
  have hy : 0 < y := by unfold y; positivity
  have ly : log y = -(3/2)*log q := by
    unfold y
    rw [log_div one_ne_zero (by positivity),log_one,log_mul hq.ne' (by positivity),
      log_sqrt hq.le]
    ring
  have fee : (((univ.erase i).card):ℝ) * y ≤ 1 / Real.sqrt q := by
    have h : (((univ.erase i).card):ℝ) ≤ q := by
      exact_mod_cast (card_erase_le (s:=univ) (a:=i)).trans (by simp)
    refine (mul_le_mul_of_nonneg_right h hy.le).trans_eq ?_
    unfold y
    field_simp
  have main := matched_tangent (hn i) (show (0:ℝ) < 1 from zero_lt_one)
  rw [log_one] at main
  have rest := sum_le_sum (s:=univ.erase i) fun j _ => matched_tangent (hn j) hy
  have hsum : (∑ j ∈ univ.erase i, u j) = 1-u i :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ i)).trans hs)
  rw [sum_sub_distrib,←sum_mul,hsum,ly,sum_const,nsmul_eq_mul] at rest
  rw [← sum_erase_add _ _ (mem_univ i)]
  linarith only [main,rest,fee]

theorem matched_size (hq : (100:ℝ) ≤ q) (u : Fin q → ℝ) (hn : ∀ j, 0 ≤ u j)
    (hs : ∑ j, u j = 1) (i : Fin q) (hi : 99/100 ≤ u i) :
    1/2 ≤ ∑ j, (u j - 1/q)^2 ∧ ∑ j, (u j - 1/q)^2 ≤ 1 - 3/2*(1-u i) := by
  have hp : 0 < (q:ℝ) := by linarith
  have hz : 1/(q:ℝ) ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) hq
  constructor
  · refine le_trans ?_ (single_le_sum (f:=fun j => (u j - 1/q)^2)
      (fun j _ => sq_nonneg _) (mem_univ i))
    exact (show (1:ℝ)/2 ≤ (98/100:ℝ)^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hi,hz]) _)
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
  have hh : u i ≤ 1 := (single_le_sum (fun j _ => hn j) (mem_univ i)).trans_eq hs
  rw [hdev,← sum_erase_add _ _ (mem_univ i)]
  linarith only [hrest,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hi),
    show 0 ≤ 1/(q:ℝ) by positivity,hh]

theorem matched_row (hq : (100:ℝ) ≤ q) (u : Fin q → ℝ) (hn : ∀ j, 0 ≤ u j)
    (hs : ∑ j, u j = 1) (hm : ∃ j, 99/100 ≤ u j) :
    (log q - 2 / Real.sqrt q)*(∑ j, (u j - 1/q)^2) ≤ log q + ∑ j, u j * log (u j) := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨h₁,h₂⟩ := matched_size hq u hn hs i hi
  have hs₁ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 2 / Real.sqrt q by positivity)
  have hs₂ := mul_le_mul_of_nonneg_left h₂ (log_nonneg (by linarith only [hq]))
  rw [show 2 / Real.sqrt q * (1/2) = 1 / Real.sqrt q by ring] at hs₁
  linarith only [hs₁,hs₂,matched_entropy (by linarith only [hq]) u hn hs i]

end PaperB.Overlap107

#print axioms PaperB.Overlap107.matched_tangent
#print axioms PaperB.Overlap107.matched_entropy
#print axioms PaperB.Overlap107.matched_size
#print axioms PaperB.Overlap107.matched_row
