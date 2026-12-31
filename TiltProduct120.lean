module
public import Reweight119
public import Independent118
public import Taylor117

@[expose] public section

/-! A product change of measure. The estimates on the logarithm of the
normalizing factor and on individual atoms only require control of the
tilt on the support of the original law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1400000
variable {A V : Type} [Fintype A] [Fintype V] {μ : A → ℝ}

theorem iid_tilt120 (hm : Law μ) (T : A → ℝ) (f : V → A) :
    iid118 μ f = iid118 (tilt119 μ T) f *
      exp ((Fintype.card V:ℝ)*log (partition119 μ T) - ∑ v, T (f v)) := by
  have he : (Fintype.card V:ℝ)*log (partition119 μ T) - ∑ v, T (f v) =
      ∑ v, (log (partition119 μ T) - T (f v)) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hp := partition_pos119 hm T
  rw [he,exp_sum,iid118,iid118,←prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  rw [tilt119,exp_sub,exp_log hp]
  field_simp

theorem log_partition120 (hm : Law μ) (T : A → ℝ) (hz : (∑ a, μ a*T a) = 0)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (ht : ∀ a, 0 < μ a → |T a| ≤ η/4) :
    log (partition119 μ T) ≤ (1+η)*(∑ a, μ a*(T a)^2)/2 := by
  have hb : partition119 μ T ≤ ∑ a,
      (μ a + μ a*T a + (1+η)*(μ a*(T a)^2)/2) := by
    refine sum_le_sum fun a _ => ?_
    rcases (hm.nn a).eq_or_lt with ha|ha
    · simp [←ha]
    exact (mul_le_mul_of_nonneg_left (exp_bound117 hη hη1 (ht a ha)) ha.le).trans_eq
      (by ring)
  rw [sum_add_distrib,sum_add_distrib,hm.total,hz,←sum_div,←mul_sum] at hb
  exact (log_le_sub_one_of_pos (partition_pos119 hm T)).trans (by linarith only [hb])

theorem tilted_half120 (hm : Law μ) (T : A → ℝ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (ht : ∀ a, 0 < μ a → |T a| ≤ η/4) :
    ∀ a, μ a ≤ 2*tilt119 μ T a := by
  apply retained119 hm
  intro a b ha hb
  have hl := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [hl,hη,hη1,(abs_le.mp (ht a ha)).2,(abs_le.mp (ht b hb)).1]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.iid_tilt120
#print axioms PaperB.Overlap107.log_partition120
#print axioms PaperB.Overlap107.tilted_half120
