module
public import Gibbs107
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! One-sided second-order estimates near zero. Parametrizing by
u ↦ u t handles either sign of the increment on a fixed interval. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1500000

private theorem endpoint117 {F G H : ℝ → ℝ} {K : ℝ}
    (hf : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt F (G u) u)
    (hg : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt G (H u) u)
    (hh : ∀ u ∈ Set.Icc (0:ℝ) 1, H u ≤ K) :
    F 1 ≤ F 0 + G 0 + K/2 := by
  let L (v : ℝ) := F v - (v*v)*(K/2)
  have hL (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : HasDerivAt L (G u-K*u) u := by
    have h : HasDerivAt (fun v : ℝ => (v*v)*(K/2)) (K*u) u := by
      rw [show K*u = (1*u+u*1)*(K/2) by ring]
      exact ((hasDerivAt_id' u).fun_mul (hasDerivAt_id' u)).mul_const _
    exact (hf u hu).fun_sub h
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope L (fun u => G u - K*u) zero_lt_one
    (fun u hu => (hL u hu).continuousAt.continuousWithinAt)
    (fun u hu => hL u (Set.Ioo_subset_Icc_self hu))
  have hsub : Set.Icc 0 u ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc le_rfl hu.2.le
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope G H hu.1
    (fun v hv => (hg v (hsub hv)).continuousAt.continuousWithinAt)
    (fun v hv => hg v (hsub (Set.Ioo_subset_Icc_self hv)))
  have h := hh v (hsub (Set.Ioo_subset_Icc_self hv))
  rw [hv',sub_zero,div_le_iff₀ hu.1] at h
  simp only [L,sub_zero,div_one,one_mul,zero_mul] at he
  linarith only [he,h]

private theorem room117 {t η u : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2)
    (ht : |t| ≤ η/4) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < 1+u*t ∧ 1 ≤ (1+η)*(1+u*t) ∧ 1 ≤ (1+η)*(1-u*t) := by
  have hh : |u*t| ≤ η/4 := by
    rw [abs_mul,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans ht
  have hroom : (1+η)*(η/4) ≤ η := by
    linarith only [hη,mul_le_mul_of_nonneg_right hη1 hη.le]
  have hp : 0 ≤ 1+η := by positivity
  refine ⟨by linarith only [hη1,(abs_le.mp hh).1],?_,?_⟩
  · linarith only [hroom,mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hp]
  · linarith only [hroom,mul_le_mul_of_nonneg_left (abs_le.mp hh).2 hp]

theorem exp_bound117 {t η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (ht : |t| ≤ η/4) :
    Real.exp t ≤ 1+t+(1+η)*t^2/2 := by
  have he (u : ℝ) : HasDerivAt (fun v => exp (v*t)) (exp (u*t)*t) u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const t).exp
  have he' (u : ℝ) : HasDerivAt (fun v => exp (v*t)*t) (exp (u*t)*t^2) u := by
    rw [sq,←mul_assoc]
    exact (he u).mul_const t
  have hb (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : exp (u*t)*t^2 ≤ (1+η)*t^2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hh := (room117 hη hη1 ht hu).2.2
    have hi := mul_le_mul_of_nonneg_left (add_one_le_exp (-(u*t))) (show 0 ≤ 1+η by positivity)
    apply le_of_mul_le_mul_right _ (exp_pos (-(u*t)))
    rw [←exp_add,add_neg_cancel,exp_zero]
    linarith only [hh,hi]
  simpa only [one_mul,zero_mul,exp_zero] using
    endpoint117 (fun u _ => he u) (fun u _ => he' u) hb

theorem log_bound117 {t η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (ht : |t| ≤ η/4) :
    (1+t)*Real.log (1+t) ≤ t+(1+η)*t^2/2 := by
  have hp (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 < 1+u*t :=
    (room117 hη hη1 ht hu).1
  have hl (u : ℝ) : HasDerivAt (fun v => 1+v*t) t u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const t).const_add 1
  have hf (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun v => (1+v*t)*log (1+v*t)) (t*log (1+u*t)+t) u := by
    have h := (hl u).fun_mul ((hl u).log (hp u hu).ne')
    simpa only [mul_div_cancel₀ _ (hp u hu).ne'] using h
  have hg (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun v => t*log (1+v*t)+t) (t^2/(1+u*t)) u := by
    rw [sq,mul_div_assoc]
    exact (((hl u).log (hp u hu).ne').const_mul t).add_const t
  have hb (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : t^2/(1+u*t) ≤ (1+η)*t^2 := by
    rw [div_le_iff₀ (hp u hu)]
    linarith only [mul_le_mul_of_nonneg_left (room117 hη hη1 ht hu).2.1 (sq_nonneg t)]
  simpa only [one_mul,zero_mul,add_zero,log_one,mul_zero,zero_add] using
    endpoint117 hf hg hb

end PaperB.Overlap107
#print axioms PaperB.Overlap107.exp_bound117
#print axioms PaperB.Overlap107.log_bound117
