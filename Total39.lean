module
public import Limit39

@[expose] public section

/-! A refinement outside the draft. A strict imbalance penalty and a
conditional limiting law for the total count, tested against bounded
Lipschitz functions. -/
open Finset Filter Real MeasureTheory
open scoped Topology Classical
namespace PaperB.Isolation

/-- A single bad coordinate already supplies a uniform strict penalty. -/
theorem deficit {I : Type*} [Fintype I] (x : I → ℝ) {a : ℝ}
    (ha : (Fintype.card I : ℝ) * a = 1) (ha' : a < 1)
    (hs : ∑ i, x i = 1) (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i < 1) (j : I) :
    (∑ i, x i * log ((1 - x i) / (1 - a))) * (1 - a) ≤ -(x j - a)^2 := by
  have h := sub_pos.mpr ha'
  rw [sum_mul]
  calc
    _ ≤ ∑ i, (x i * a - x i ^ 2) := by
      apply sum_le_sum
      intro i _
      have ht := log_le_sub_one_of_pos (div_pos (sub_pos.mpr (hu i)) h)
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (hx i)) h.le) ?_
      apply le_of_eq
      field_simp
      ring
    _ = -∑ i, (x i - a)^2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        sum_const, card_univ, nsmul_eq_mul, hs]
      nlinarith [congrArg (fun z : ℝ ↦ z * a) ha]
    _ ≤ _ := neg_le_neg (single_le_sum (f := fun i ↦ (x i - a)^2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ j))

namespace Trial
variable {A : Type*} [Fintype A] (T : Trial A)

/-- We first compare expectations *before* dividing by the simplicity
probability. The mean of the restricted count is over all pairings. -/
lemma discarded (D : A → ℕ × ℕ) (hD : ∀ j, j ∈ T.S ↔ D j = (0,0))
    (hz : 0 < T.mean T.Z) (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x - y|)
    {u : ℝ} (hu : 0 ≤ u) (a : ℝ) :
    |(∑ j ∈ T.S, T.w j * f (u * T.Y j)) -
      T.mean (fun j ↦ good (T.observe D j) * f (a * (T.observe D j).1))| ≤
      u * T.mean (fun j ↦ T.Y j - T.Z j) + |u * T.mean T.Z - a| := by
  let b := |u * T.mean T.Z - a| / T.mean T.Z
  have hb : 0 ≤ b := div_nonneg (abs_nonneg _) hz.le
  have err j : |u * T.Y j - a * (T.Z j / T.mean T.Z)| ≤
      u * (T.Y j - T.Z j) + b * T.Z j := by
    rw [show u * T.Y j - a * (T.Z j / T.mean T.Z) =
      u * (T.Y j - T.Z j) + (u * T.mean T.Z - a) / T.mean T.Z * T.Z j by
        field_simp
        ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hu (sub_nonneg.mpr (T.sub j))),
      abs_mul, abs_div, abs_of_pos hz, abs_of_nonneg (T.hz j)]
  have eid : T.mean (fun j ↦ good (T.observe D j) * f (a * (T.observe D j).1)) =
      ∑ j ∈ T.S, T.w j * f (a * (T.Z j / T.mean T.Z)) := by
    unfold mean good observe
    simp only [← hD, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, ← sum_filter]
    simp [mean]
  have rhs : u * T.mean (fun j ↦ T.Y j - T.Z j) + |u * T.mean T.Z - a| =
      ∑ j, T.w j * (u * (T.Y j - T.Z j) + b * T.Z j) := by
    calc
      _ = u * T.mean (fun j ↦ T.Y j - T.Z j) + b * T.mean T.Z := by
        rw [show b * T.mean T.Z = |u * T.mean T.Z - a| from div_mul_cancel₀ _ hz.ne']
      _ = _ := by
        unfold mean
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intros
        ring
  rw [eid, ← sum_sub_distrib, rhs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T.S) fun j _ _ ↦
    mul_nonneg (T.hw j) (add_nonneg (mul_nonneg hu (sub_nonneg.mpr (T.sub j)))
      (mul_nonneg hb (T.hz j))))
  apply sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul, abs_of_nonneg (T.hw j)]
  exact mul_le_mul_of_nonneg_left ((hf _ _).trans (err j)) (T.hw j)
end Trial

/-- The normalized unrestricted count conditioned on simplicity has
the same limiting law as the restricted count. Here u is the scale
exp(-ns), and a is the positive first-moment prefactor. -/
theorem unrestricted {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (X : ∀ i, Trial (Ω i)) (D : ∀ i, Ω i → ℕ × ℕ)
    (hD : ∀ i j, j ∈ (X i).S ↔ D i j = (0,0))
    {l : Filter ι} {u : ι → ℝ} {a : ℝ} (hu : ∀ i, 0 < u i) (ha : 0 < a)
    (prefactor : Tendsto (fun i ↦ u i * (X i).mean (X i).Z) l (𝓝 a))
    (outside : Tendsto (fun i ↦ u i * (X i).mean (fun j ↦ (X i).Y j - (X i).Z j)) l (𝓝 0))
    {μ : Measure Joint} [IsFiniteMeasure μ]
    (joint : ∀ g : Joint → ℝ, Continuous g → (∀ p, |g p| ≤ 1) →
      Tendsto (fun i ↦ (X i).mean (fun j ↦ g ((X i).observe (D i) j))) l (𝓝 (∫ p, g p ∂μ)))
    (prob : 0 < ∫ p, good p ∂μ)
    (f : ℝ → ℝ) (hfc : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hf : ∀ x y, |f x - f y| ≤ |x - y|) :
    Tendsto (fun i ↦ (∑ j ∈ (X i).S, (X i).w j * f (u i * (X i).Y j)) / (X i).mass)
      l (𝓝 ((∫ p : Joint, good p * f (a * p.1) ∂μ) / ∫ p, good p ∂μ)) := by
  have mass : Tendsto (fun i ↦ (X i).mass) l (𝓝 (∫ p, good p ∂μ)) := by
    apply (joint good good_cont (by intro p; unfold good; split <;> simp)).congr'
    exact Eventually.of_forall fun i ↦ (X i).detect (D i) (hD i)
  let g : Joint → ℝ := fun p ↦ good p * f (a * p.1)
  have hg : Continuous g := good_cont.mul (hfc.comp (continuous_const.mul continuous_fst))
  have hg' : ∀ p, |g p| ≤ 1 := by
    intro p
    unfold g good
    split <;> simp [hb]
  let m i := (X i).mean (fun j ↦ g ((X i).observe (D i) j))
  let z i := ∑ j ∈ (X i).S, (X i).w j * f (u i * (X i).Y j)
  have h0 := tendsto_iff_norm_sub_tendsto_zero.mp prefactor
  have hd : Tendsto (fun i ↦ z i - m i) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using outside.add h0)
      (Eventually.of_forall fun i ↦ norm_nonneg _) ?_
    filter_upwards [prefactor.eventually_const_lt ha] with i hi
    have hz : 0 < (X i).mean (X i).Z := pos_of_mul_pos_right hi (hu i).le
    simp only [sub_zero, Real.norm_eq_abs]
    exact (X i).discarded (D i) (hD i) hz f hf (hu i).le a
  have hfin : Tendsto z l (𝓝 (∫ p, g p ∂μ)) := by
    have hm : Tendsto m l (𝓝 (∫ p, g p ∂μ)) := joint g hg hg'
    simpa using hd.add hm
  exact hfin.div mass prob.ne'

end PaperB.Isolation
