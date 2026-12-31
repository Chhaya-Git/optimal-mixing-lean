module
public import Root136
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.Distributions.Poisson.Basic

@[expose] public section

/-! A probability space carrying the independent Poisson cycle counts and their finite laws. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open MeasureTheory ProbabilityTheory

theorem space138 (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ X : ℕ → Ω → ℕ,
      IsProbabilityMeasure μ ∧ (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
      ∀ i n, μ.real {ω | X i ω = n} = pois125 (a i) n := by
  obtain ⟨Ω,m,μ,X,hm,hl,hi,hp⟩ := exists_hasLaw_indepFun (fun _ : ℕ => ℕ)
    (fun i => poissonMeasure (a i).toNNReal)
  refine ⟨Ω,m,μ,X,hp,hm,hi,fun i n => ?_⟩
  rw [(hl i).measureReal_eq (p := fun y => y = n) (measurableSet_singleton n)]
  change (poissonMeasure (a i).toNNReal).real {n} = _
  simpa only [pois125,Real.coe_toNNReal _ (ha i)] using poissonMeasure_real_singleton (a i).toNNReal n

theorem joint138 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ}
    {a : ℕ → ℝ} (hi : iIndepFun X μ)
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (a i) n)
    {k : ℕ} (x : Fin k → ℕ) :
    μ.real {ω | (fun i : Fin k => X i.val ω) = x} = law125 a x := by
  have hh := hi.precomp (g := fun i : Fin k => i.val) Fin.val_injective
  have hs := hh.meas_iInter (s := fun i => {ω | X i.val ω = x i})
    (fun i => ⟨{x i},measurableSet_singleton _,rfl⟩)
  have he : {ω | (fun i : Fin k => X i.val ω) = x} = ⋂ i : Fin k, {ω | X i.val ω = x i} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,funext_iff]
  rw [he,measureReal_def,hs,ENNReal.toReal_prod,law125]
  exact Finset.prod_congr rfl (fun i _ => hx i.val (x i))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.space138
#print axioms PaperB.Overlap107.joint138
