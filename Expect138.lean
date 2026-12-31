module
public import Cut138
public import Split138

@[expose] public section

/-! Independence of the first two counts cancels the probability of
simplicity. The graph limit therefore uses the unconditioned tail. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 1800000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℕ} {d q : ℕ}

theorem expect138 (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n)
    (f : ℝ → ℝ) (k m : ℕ) :
    poissonTest136 d q f (k+2) (m+1) =
      ∫ ω, truncated138 d q f k (m+1) (fun i => X (i+2) ω) ∂μ := by
  have hat := fun k (x : Fin k → ℕ) => joint138 hi hx x
  rw [cut138 hX hat,split138 hX hi _ (measurable_truncated138 _ _ _ _ _),
    simple_prob138 hat,mul_div_cancel_left₀ _ (simple_pos136 _).ne']

theorem graph_limit138 (hq : 2 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n)
    (f : ℝ → ℝ) (hf : ∀ x y, |f x - f y| ≤ |x-y|) {y : ℝ}
    (hy : ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |(∫ ω, truncated138 d q f k m (fun i => X (i+2) ω) ∂μ) - y| < η) :
    Tendsto (graphTest136 d q f) (evenSizes115 d) (nhds y) := by
  obtain ⟨z,hz,ht⟩ := tests136 hq hl hb hs f hf
  suffices z = y by rwa [←this]
  apply double_unique136 ht
  intro η hη
  obtain ⟨k₀,hk⟩ := eventually_atTop.1 (hy η hη)
  refine eventually_atTop.2 ⟨k₀+2,fun k h => ?_⟩
  obtain ⟨m₀,hm⟩ := eventually_atTop.1 (hk (k-2) (by omega))
  refine eventually_atTop.2 ⟨m₀+1,fun m hm' => ?_⟩
  have he := expect138 (q := q) hX hi hx f (k-2) (m-1)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ k),Nat.sub_add_cancel (by omega : 1 ≤ m)] at he
  rw [he]
  exact hm m (by omega)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.expect138
#print axioms PaperB.Overlap107.graph_limit138
