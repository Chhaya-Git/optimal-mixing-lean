module
public import JSSharpUnmatched
public import JSSharpMatched

@[expose] public section

/-!
Entropy of a balanced overlap, with a quadratic bonus vanishing at
both endpoints. The alignment and rectangular count use Align107 and
Localise107. Only the last corollary uses a profile or a degree.
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 2000000

variable {q : ℕ} {x : Fin q → Fin q → ℝ}

namespace Sharp

theorem row_nn (x : Fin q → Fin q → ℝ) (i : Fin q) : 0 ≤ rowS x i :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem cell_nn (H : Balanced x) (i j : Fin q) : 0 ≤ R x i j :=
  mul_nonneg (Nat.cast_nonneg _) (H.nn i j)

theorem row_bound (H : Balanced x) (ha : Aligned x) (hq : (100:ℝ) ≤ q)
    (hl : 10000 ≤ log (q:ℝ)) (i : Fin q) :
    ((q:ℝ)*log q/((q:ℝ)-1) - 16/(q:ℝ))*rowS x i +
      (if i ∈ J x then 1-R x i i else 0) +
      (if i ∈ (J x)ᶜ then rowS x i / 2 +
        (((J x).filter (tiny x i)).card : ℝ) * (1/(100*(q:ℝ))) else 0) ≤
      2*log q + (q:ℝ)*∑ j, x i j*log (x i j) := by
  rw [←row_info H]
  by_cases hi : i ∈ J x
  · rw [ite_eq_left hi,ite_eq_right (notMem_compl.mpr hi),add_zero]
    exact matched_row hq hl (R x i) (cell_nn H i) (row_sum H i) i ((ha.diagonal i).mp hi)
  rw [ite_eq_right hi,ite_eq_left (mem_compl.mpr hi),add_zero]
  have hA : (q:ℝ)*log q/((q:ℝ)-1) ≤ log q + 1/2 := by
    have hm := pow_div_factorial_le_exp (log q) (by linarith only [hl]) 2
    rw [exp_log (by linarith only [hq])] at hm
    norm_num [Nat.factorial] at hm
    rw [div_le_iff₀ (by linarith only [hq])]
    linarith only [hm,hl,mul_le_mul_of_nonneg_right hl (by linarith only [hl] : 0 ≤ log (q:ℝ))]
  have hc : (q:ℝ)*log q/((q:ℝ)-1)-16/(q:ℝ) ≤ log q + 1/2 :=
    (sub_le_self _ (by positivity)).trans hA
  linarith only [row_unmatched H hq hl i hi (J x),mul_le_mul_of_nonneg_right hc (row_nn x i)]

theorem sum_bound (H : Balanced x) (ha : Aligned x) (hq : (100:ℝ) ≤ q)
    (hl : 10000 ≤ log (q:ℝ)) :
    ((q:ℝ)*log q/((q:ℝ)-1)-16/(q:ℝ)) * dev x +
      (∑ i ∈ J x, (1-R x i i)) +
      ((∑ i ∈ (J x)ᶜ, rowS x i)/2 + (tinyCount x:ℝ)*(1/(100*(q:ℝ)))) ≤
      (q:ℝ)*info x := by
  have hb := sum_le_sum (s:=univ) fun i _ => row_bound H ha hq hl i
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,Fintype.sum_ite_mem,
    Fintype.sum_ite_mem,sum_add_distrib,←sum_div,←sum_mul,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at hb
  have he : (tinyCount x:ℝ) = ∑ i ∈ (J x)ᶜ, (((J x).filter (tiny x i)).card:ℝ) := by
    rw [tinyCount,Nat.cast_sum]
  rw [he,info,mul_add]
  exact hb

theorem deficit (H : Balanced x) :
    (q:ℝ)-1-dev x ≤ ((J x)ᶜ.card:ℝ) + 2*∑ i ∈ J x, (1-R x i i) := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have hi (i : Fin q) :
      1-1/(q:ℝ)-rowS x i ≤ (if i ∈ (J x)ᶜ then (1:ℝ) else 0) +
        2*(if i ∈ J x then 1-R x i i else 0) := by
    by_cases hj : i ∈ J x
    · rw [ite_eq_left hj,ite_eq_right (notMem_compl.mpr hj)]
      have hdev : rowS x i = (∑ j, (R x i j)^2) - 1/q := by
        simp only [rowS,sub_sq, sum_add_distrib, sum_sub_distrib, ←sum_mul, ←mul_sum, row_sum H,
          sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
        ring
      linarith only [hdev,sq_nonneg (1-R x i i),
        single_le_sum (f:=fun j => R x i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)]
    rw [ite_eq_right hj,ite_eq_left (mem_compl.mpr hj)]
    linarith only [row_nn x i,show 0 ≤ 1/(q:ℝ) by positivity]
  have hb := sum_le_sum (s:=univ) fun i _ => hi i
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sub,mul_one,
    mul_div_cancel₀ _ hp.ne',sum_add_distrib,Fintype.sum_ite_mem,sum_const,
    nsmul_eq_mul,mul_one,←mul_sum,Fintype.sum_ite_mem] at hb
  exact hb

theorem bonus (H : Balanced x) :
    dev x * ((q:ℝ)-1-dev x)/(100*(q:ℝ)) ≤
      (∑ i ∈ J x, (1-R x i i)) +
      ((∑ i ∈ (J x)ᶜ, rowS x i)/2 + (tinyCount x:ℝ)*(1/(100*(q:ℝ)))) := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have hU : 0 ≤ ∑ i ∈ (J x)ᶜ, rowS x i := sum_nonneg fun i _ => row_nn x i
  have hY : 0 ≤ ∑ i ∈ J x, (1-R x i i) := sum_nonneg fun i _ =>
    sub_nonneg.mpr ((single_le_sum (fun j _ => cell_nn H i j) (mem_univ i)).trans_eq (row_sum H i))
  have hZ : dev x ≤ q :=
    (sum_le_sum (s:=univ) fun i _ => local_row H i).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin])
  rw [div_le_iff₀ (by positivity),add_mul,add_mul,mul_assoc (tinyCount x:ℝ),one_div,
    inv_mul_cancel₀ (by positivity)]
  linarith only [local_product H,mul_le_mul_of_nonneg_left (deficit H) (dev_nn x),
    mul_le_mul_of_nonneg_left hZ hY,mul_nonneg hp.le hU,mul_nonneg hp.le hY]

end Sharp

theorem Balanced.sharp_entropy (H : Balanced x) (hq : (100:ℝ) ≤ q)
    (hl : 10000 ≤ log (q:ℝ)) :
    ((q:ℝ)*log q/((q:ℝ)-1)-16/(q:ℝ)) * dev x +
      dev x * ((q:ℝ)-1-dev x)/(100*(q:ℝ)) ≤ (q:ℝ)*info x := by
  obtain ⟨σ,H',ha,hz,hi,_⟩ := align H
  rw [←hz,←hi]
  exact (add_le_add le_rfl (Sharp.bonus H')).trans
    (by rw [← add_assoc]; exact Sharp.sum_bound H' ha hq hl)

theorem Profile.sharp_entropy {d q : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ}
    (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ)) (h : nearColourability d q) :
    ((q:ℝ)*log q/((q:ℝ)-1)-16/(q:ℝ)) * dev x +
      dev x * ((q:ℝ)-1-dev x)/(100*(q:ℝ)) ≤ (q:ℝ)*info x := by
  have W := coreWide hl h.1
  exact D.bal.sharp_entropy (by linarith only [W.many]) (by linarith only [W.big])

end PaperB.Overlap107

#print axioms PaperB.Overlap107.Balanced.sharp_entropy
#print axioms PaperB.Overlap107.Profile.sharp_entropy
