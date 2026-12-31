module
public import Isolation39
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Passing the joint limiting law of the normalized restricted count
and the two defect counts to the uniform simple graph. -/
open Real Filter MeasureTheory Finset
open scoped Classical Topology
noncomputable section
namespace PaperB.Isolation

abbrev Joint := ℝ × (ℕ × ℕ)

/-- The indicator of having no loops and no parallel pairs. -/
def good (p : Joint) : ℝ := if p.2 = (0, 0) then 1 else 0

lemma good_cont : Continuous good :=
  (continuous_of_discreteTopology (f := fun z : ℕ × ℕ ↦ if z = (0,0) then (1:ℝ) else 0)).comp
    continuous_snd

def test (k : ℕ) (p : Joint) : ℝ :=
  good p * max 0 (min 1 (2 - ((k : ℝ) + 1) * p.1))

lemma test_cont (k : ℕ) : Continuous (test k) :=
  good_cont.mul (continuous_const.max
    (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_fst))))

lemma test_bounds (k : ℕ) (p : Joint) : 0 ≤ test k p ∧ test k p ≤ 1 := by
  unfold test good
  split_ifs <;> simp

variable {μ : Measure Joint} [IsFiniteMeasure μ]

lemma test_vanish (hp : ∀ᵐ p ∂μ, p.2 = (0,0) → 0 < p.1) :
    Tendsto (fun k ↦ ∫ p, test k p ∂μ) atTop (𝓝 0) := by
  have h : ∀ᵐ p ∂μ, Tendsto (fun k ↦ test k p) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [hp] with p hpos
    by_cases hg : p.2 = (0,0)
    · have he := (tendsto_atTop_add_const_right atTop (1:ℝ)
        tendsto_natCast_atTop_atTop).atTop_mul_const (hpos hg)
      apply tendsto_const_nhds.congr'
      filter_upwards [he.eventually (eventually_ge_atTop 2)] with k hk
      have hle : min (1:ℝ) (2 - ((k:ℝ)+1) * p.1) ≤ 0 :=
        le_trans (min_le_right _ _) (sub_nonpos.mpr hk)
      simp [test, max_eq_left hle]
    · simp [test, good, hg]
  have hb : ∀ k, ∀ᵐ p ∂μ, ‖test k p‖ ≤ (1:ℝ) := fun k ↦
    Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (test_bounds k p).1]
      exact (test_bounds k p).2
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (F := test) (f := fun _ ↦ (0:ℝ))
    (fun _ ↦ (1:ℝ)) (fun k ↦ (test_cont k).aestronglyMeasurable)
    (integrable_const _) hb h

namespace Trial
variable {A : Type*} [Fintype A] (T : Trial A)

/-- A defect count taking values in a discrete space avoids any assumption
that the limiting number of loops or double edges has no atoms. -/
def observe (defects : A → ℕ × ℕ) (j : A) : Joint :=
  (T.Z j / T.mean T.Z, defects j)

lemma detect (D : A → ℕ × ℕ) (hD : ∀ j, j ∈ T.S ↔ D j = (0,0)) :
    T.mean (fun j ↦ good (T.observe D j)) = T.mass := by
  unfold mean mass good observe
  simp only [← hD, mul_ite, mul_one, mul_zero, ← sum_filter]
  simp

lemma compare (D : A → ℕ × ℕ) (hD : ∀ j, j ∈ T.S ↔ D j = (0,0))
    (hz : 0 < T.mean T.Z) (k : ℕ) :
    T.small (1 / ((k:ℝ) + 1)) ≤ T.mean (fun j ↦ test k (T.observe D j)) := by
  unfold small
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := T.S) (t := univ)
    (f := fun j ↦ T.w j * test k (T.observe D j)) (subset_univ _)
    (fun j _ _ ↦ mul_nonneg (T.hw j) (test_bounds _ _).1))
  apply sum_le_sum
  intro j hj
  split_ifs with ht
  · have ht' := (div_le_iff₀ hz).mpr ht
    have ha : (T.Z j / T.mean T.Z) * ((k:ℝ)+1) ≤ 1 :=
      (le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)).mp ht'
    rw [mul_comm] at ha
    have hb : 1 ≤ 2 - ((k:ℝ)+1) * (T.Z j / T.mean T.Z) := by linarith
    simp [test, good, observe, (hD j).mp hj, min_eq_left hb]
  · exact mul_nonneg (T.hw j) (test_bounds _ _).1
end Trial

/-- The three inputs from small-subgraph conditioning are joint convergence
(tested on continuous functions bounded by one), positive limiting simplicity
probability, and positivity of the first coordinate almost surely on this event. -/
theorem of_joint {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (X : ∀ i, Trial (Ω i)) (D : ∀ i, Ω i → ℕ × ℕ)
    (hD : ∀ i j, j ∈ (X i).S ↔ D i j = (0,0)) {l : Filter ι} {n : ι → ℝ} {s : ℝ}
    (hn : Tendsto n l atTop)
    (upper : ∀ t : ℝ, 0 < t → ∀ᶠ i in l,
      (X i).mean (X i).Y ≤ exp (n i * (s + t)))
    (lower : ∀ t : ℝ, 0 < t → ∀ᶠ i in l,
      exp (n i * (s - t)) ≤ (X i).mean (X i).Z)
    (joint : ∀ f : Joint → ℝ, Continuous f → (∀ p, |f p| ≤ 1) →
      Tendsto (fun i ↦ (X i).mean (fun j ↦ f ((X i).observe (D i) j))) l (𝓝 (∫ p, f p ∂μ)))
    (prob : 0 < ∫ p, good p ∂μ) (hp : ∀ᵐ p ∂μ, p.2 = (0,0) → 0 < p.1)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i ↦ (X i).failure (n i) s ε / (X i).mass) l (𝓝 0) := by
  have hgood := joint good good_cont (by intro p; unfold good; split <;> simp)
  have hs := hgood.eventually_const_lt (half_lt_self prob)
  refine log_rate X hn (half_pos prob) ?_ upper lower ?_ ε hε
  · filter_upwards [hs] with i hi
    rw [← (X i).detect (D i) (hD i)]
    exact hi.le
  intro b hb
  obtain ⟨k,hk⟩ := ((test_vanish hp).eventually_lt_const hb).exists
  have ht := joint (test k) (test_cont k) (fun p ↦ by
    rw [abs_of_nonneg (test_bounds _ _).1]
    exact (test_bounds _ _).2)
  refine ⟨1 / ((k:ℝ) + 1), by positivity, ?_⟩
  filter_upwards [lower 1 one_pos, ht.eventually_lt_const hk] with i hi hi'
  exact ((X i).compare (D i) (hD i) ((exp_pos _).trans_le hi) k).trans hi'.le

end PaperB.Isolation
