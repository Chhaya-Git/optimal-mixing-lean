module
public import Graph136
public import Main135

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset SlotsBF50 GraphBM50 Filter
set_option maxHeartbeats 1900000
variable {d q n : ℕ} {ℓ r ε : ℝ}

theorem balanced_average136 (h : Even (n*d)) (q : ℕ) (ε : ℝ) :
    (∑ σ, pairLaw125 d n σ * balancedCount118 (deal125 h) σ q ε) =
      moment118 (deal125 h) q ε 1 := by
  simp only [pairLaw125,uniformWeight125,one_div,inv_mul_eq_div,←sum_div,moment118,pow_one]
  congr 3 <;> exact Subsingleton.elim _ _

theorem normalized_mean136 (h : Even (n*d)) (q : ℕ) (ε : ℝ) :
    (∑ σ, pairLaw125 d n σ * normalized125 d q ε n σ) ≤ 1 := by
  simp only [normalized125,dite_eq_left h,←mul_div_assoc,←sum_div,balanced_average136 h]
  by_cases hm : moment118 (deal125 h) q ε 1 = 0
  · simp [hm]
  rw [div_self hm]

theorem normalized_mul136 (h : Even (n*d)) (q : ℕ) (ε : ℝ) (σ : space125 d n) :
    moment118 (deal125 h) q ε 1 * normalized125 d q ε n σ =
      balancedCount118 (deal125 h) σ q ε := by
  rw [normalized125,dite_eq_left h]
  by_cases hm : moment118 (deal125 h) q ε 1 = 0
  · have hs : (∑ τ, pairLaw125 d n τ * balancedCount118 (deal125 h) τ q ε) = 0 :=
      (balanced_average136 h q ε).trans hm
    have hr := (sum_eq_zero_iff_of_nonneg (fun τ _ => by
      unfold pairLaw125 uniformWeight125 balancedCount118; positivity)).mp hs σ (mem_univ σ)
    have hp : 0 < pairLaw125 d n σ := by unfold pairLaw125 uniformWeight125; positivity
    rw [hm,zero_mul,(mul_eq_zero.mp hr).resolve_left hp.ne']
  exact mul_div_cancel₀ _ hm

private theorem point_transfer136 (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x-y|)
    {u v a p c z m : ℝ} (h : v ≤ u) (ha : 0 ≤ a) (hp : 0 ≤ p) (hz : 0 ≤ z) (hm : m*z = v) :
    |p * f (a*u) - p * f (c*z)| ≤ a * (p * (u-v)) + |a*m-c| * (p*z) := by
  rw [←mul_sub,abs_mul,abs_of_nonneg hp]
  apply le_trans (mul_le_mul_of_nonneg_left (hf _ _) hp)
  rw [show a*u-c*z = a*(u-v)+(a*m-c)*z by rw [←hm]; ring]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp)
  rw [abs_of_nonneg (mul_nonneg ha (sub_nonneg.mpr h)),abs_mul,abs_of_nonneg hz]
  exact le_of_eq (by ring)

theorem transfer_bound136 (h : Even (n*d)) (q : ℕ) (ε : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ |x-y|) (a c : ℝ) (ha : 0 ≤ a) :
    |simpleMass136 d n * graphMean136 d (fun G : Network (Fin n) => f (a * Y115 q G)) -
      ∑ σ, if simple125 d n σ then pairLaw125 d n σ * f (c * normalized125 d q ε n σ) else 0| ≤
    a * (∑ σ, if simple125 d n σ then pairLaw125 d n σ *
      (fullCount135 (deal125 h) σ q - balancedCount118 (deal125 h) σ q ε) else 0) +
      |a * moment118 (deal125 h) q ε 1 - c| := by
  rw [←graph136 h,←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hl := mul_le_mul_of_nonneg_left (normalized_mean136 h q ε)
    (abs_nonneg (a*moment118 (deal125 h) q ε 1-c))
  rw [mul_one] at hl
  apply le_trans _ (add_le_add (le_refl _) hl)
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hp : 0 ≤ pairLaw125 d n σ := by unfold pairLaw125 uniformWeight125; positivity
  have hz := normalized_nn126 d q ε n σ
  by_cases hs : simple125 d n σ
  · simp only [hs,ite_true]
    rw [simple125,dite_eq_left h] at hs
    rw [←full_eq135 _ _ _ hs]
    exact point_transfer136 f hf (balanced_le_full135 _ _ _ _) ha hp hz
      (normalized_mul136 h q ε σ)
  simp only [hs,ite_false,mul_zero,sub_self,abs_zero,zero_add]
  exact mul_nonneg (abs_nonneg _) (mul_nonneg hp hz)

theorem Scale.transfer136 (H : Scale d q ℓ r) (he : 0 < ε) (f : ℝ → ℝ)
    (hf : ∀ x y, |f x - f y| ≤ |x-y|) :
    Tendsto (fun n =>
      simpleMass136 d n * graphMean136 d (fun G : Network (Fin n) =>
        f (exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G)) -
      ∑ σ, if simple125 d n σ then
        pairLaw125 d n σ * f (first134 d q * normalized125 d q ε n σ) else 0)
      (evenSizes115 d) (nhds 0) := by
  have hl := (H.first_balanced135 he).sub (tendsto_const_nhds (x := first134 d q))
  rw [sub_self] at hl
  have ht := (H.selected_gap135 he (simple125 d)).add hl.abs
  rw [abs_zero,add_zero] at ht
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  filter_upwards [even_eventually125 d,ht.eventually (gt_mem_nhds hη)] with n hn hu
  rw [Real.dist_eq,sub_zero]
  rw [dite_eq_left hn,dite_eq_left hn] at hu
  exact lt_of_le_of_lt (transfer_bound136 hn q ε f hf _ _ (exp_pos _).le) hu

end PaperB.Overlap107
#print axioms PaperB.Overlap107.transfer_bound136
#print axioms PaperB.Overlap107.Scale.transfer136
#print axioms PaperB.Overlap107.balanced_average136
#print axioms PaperB.Overlap107.normalized_mean136
#print axioms PaperB.Overlap107.normalized_mul136
