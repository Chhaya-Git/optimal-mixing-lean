module
public import Poisson138
public import Space138
public import Scalar138

@[expose] public section

/-! A positive independent multiplier cannot cancel the variation
between the zero and one atoms of a Poisson likelihood ratio. -/
noncomputable section
namespace PaperB.Overlap107
open Real MeasureTheory ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℕ} {a t : ℝ}

theorem variation_ne138 (hx : ∀ n, μ.real {ω | X ω = n} = pois125 a n)
    (ha : 0 < a) (ht : t ≠ 0) {Y : Ω → ℝ} (hi : IndepFun X Y μ)
    (hp : ∀ᵐ ω ∂μ, 0 < Y ω) (c : ℝ) :
    ¬ ∀ᵐ ω ∂μ, ratio125 a t (X ω) * Y ω = c := by
  intro he
  have at_atom (n : ℕ) : ∀ᵐ ω ∂μ, ratio125 a t n * Y ω = c := by
    let B : Set ℝ := {y | ¬ratio125 a t n * y = c}
    have hm : MeasurableSet B :=
      ((measurableSet_singleton c).preimage (measurable_const.mul measurable_id)).compl
    have hn : μ (X ⁻¹' {n}) ≠ 0 := by
      apply (measureReal_ne_zero_iff (measure_ne_top μ _)).mp
      change μ.real {ω | X ω = n} ≠ 0
      rw [hx, pois125]
      positivity
    have hh : μ (X ⁻¹' {n} ∩ Y ⁻¹' B) = 0 := by
      apply measure_mono_null _ (ae_iff.mp he)
      rintro ω ⟨hw, hy⟩
      change X ω = n at hw
      change ¬ratio125 a t (X ω) * Y ω = c
      rw [hw]
      exact hy
    rw [hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton n) hm] at hh
    exact ae_iff.mpr ((mul_eq_zero.mp hh).resolve_left hn)
  obtain ⟨ω,hpω,h₀,h₁⟩ := (hp.and ((at_atom 0).and (at_atom 1))).exists
  have hr := mul_right_cancel₀ hpω.ne' (h₁.trans h₀.symm)
  simp only [ratio125,pow_one,pow_zero] at hr
  exact ht (by linarith only [mul_left_cancel₀ (exp_pos _).ne' hr])

theorem variation138 (_hX : Measurable X)
    (hx : ∀ n, μ.real {ω | X ω = n} = pois125 a n) (ha : 0 < a) (ht : 0 < t)
    {Y : Ω → ℝ} (_hm : Measurable Y) (hi : IndepFun X Y μ)
    (hp : ∀ᵐ ω ∂μ, 0 < Y ω) (c : ℝ) :
    ¬ ∀ᵐ ω ∂μ, ratio125 a t (X ω) * Y ω = c :=
  variation_ne138 hx ha ht.ne' hi hp c

end PaperB.Overlap107
#print axioms PaperB.Overlap107.variation_ne138
#print axioms PaperB.Overlap107.variation138
