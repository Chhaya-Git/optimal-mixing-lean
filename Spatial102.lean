module
public import Compare99
public import FewBD50
public import LevelsBR50

@[expose] public section

/-! The spatial event contains no colour parameter. The auxiliary
comparison palette supplies the numerical range needed for the graph
estimate without a restriction on the palette being sampled. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 EnsembleY50
set_option maxHeartbeats 1200000
variable {V : Type*} [Fintype V] {d : ℕ} {ℓ : ℝ}

theorem spatial102 (H : ScopeH50.Data (Fintype.card V) d ℓ)
    (hm : Even (Fintype.card V*d)) (hn : (d:ℝ)^6 ≤ Fintype.card V) :
    uniform d (fun G : Network V => ¬Join66.Spatial G ℓ 140000
      (ThresholdBD50.radius (Fintype.card V) ℓ) (ThresholdBD50.limit ℓ)) ≤
      2*d/((Fintype.card V:ℝ)*√ℓ) + WeightedBP50.error (Fintype.card V) d ℓ :=
  LawM50.combine d (FewBD50.probability H) (LevelsBR50.probability (range99 H hn) hm)
    (fun _ _ hf hj => ⟨ThresholdBD50.pos H,hf,by norm_num,hj⟩)

theorem spatial_small102 (H : ScopeH50.Data (Fintype.card V) d ℓ)
    (hm : Even (Fintype.card V*d)) (hn : (d:ℝ)^6 ≤ Fintype.card V) :
    uniform d (fun G : Network V => ¬Join66.Spatial G ℓ 140000
      (ThresholdBD50.radius (Fintype.card V) ℓ) (ThresholdBD50.limit ℓ)) ≤
      5*(d:ℝ)^3/Fintype.card V := by
  have hℓ : 1 ≤ ℓ := by linarith only [H.hl]
  have hd : 1 ≤ (d:ℝ) := hℓ.trans H.high
  have he : exp (-(PayBP50.floor (Fintype.card V) d * ℓ)) ≤
      (d:ℝ)^3/Fintype.card V := by
    have hp : 0 < (d:ℝ)^3 := pow_pos H.hd _
    rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) H.hn,one_mul]
    apply (div_le_iff₀' hp).mp
    exact (le_mul_of_one_le_right (by positivity) hℓ).trans
      (by unfold PayBP50.floor; linarith only
        [add_one_le_exp ((Fintype.card V:ℝ)/(d:ℝ)^3 * ℓ)])
  have hr : 1 ≤ √ℓ := by rw [Real.le_sqrt (by norm_num) H.hℓ.le]; simpa using hℓ
  have hb := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2*d)
    H.hn (le_mul_of_one_le_right H.hn.le hr)
  refine (spatial102 H hm hn).trans ?_
  unfold WeightedBP50.error
  have hc := div_le_div_of_nonneg_right (le_self_pow₀ hd (by decide : 3 ≠ 0)) H.hn.le
  simp only [mul_div_assoc] at hb ⊢
  linarith only [he,hb,hc]

private theorem uniform_le_one102 (Q : Network V → Prop) : uniform d Q ≤ 1 := by
  unfold uniform
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)

/-- With no size condition, the cost is trivial when n < d^6. -/
theorem spatial_all102 (H : ScopeH50.Data (Fintype.card V) d ℓ)
    (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => ¬Join66.Spatial G ℓ 140000
      (ThresholdBD50.radius (Fintype.card V) ℓ) (ThresholdBD50.limit ℓ)) ≤
      5*(d:ℝ)^6/Fintype.card V := by
  rcases le_or_gt ((d:ℝ)^6) (Fintype.card V:ℝ) with hn|hn
  · have hd : 1 ≤ (d:ℝ) := by linarith only [H.hl,H.high]
    exact (spatial_small102 H hm hn).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide : 3 ≤ 6))
        (by norm_num)) H.hn.le)
  refine le_trans (b:=(1:ℝ)) ?_ ((one_le_div H.hn).mpr (by linarith only [hn,H.hn]))
  exact uniform_le_one102 _

end PaperB.Redraw93
#print axioms PaperB.Redraw93.spatial102
#print axioms PaperB.Redraw93.spatial_small102
#print axioms PaperB.Redraw93.spatial_all102
