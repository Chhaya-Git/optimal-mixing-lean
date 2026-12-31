module
public import Space138
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! Separating the two forbidden cycle counts from all later cycle counts. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open MeasureTheory ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ}

theorem split_groups138 (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    {I J : Type} (f : I → ℕ) (g : J → ℕ) (hs : ∀ i j, f i ≠ g j) :
    IndepFun (fun ω i => X (f i) ω) (fun ω j => X (g j) ω) μ := by
  have hd : Disjoint (Set.range f) (Set.range g) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact hs i j
  rw [IndepFun_iff_Indep]
  apply indep_of_indep_of_le (indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi.iIndep hd)
  · rw [MeasurableSpace.comap_process_pi (fun i => X (f i))]
    refine iSup_le fun i => ?_
    exact le_iSup₂_of_le (f i) ⟨i,rfl⟩ le_rfl
  rw [MeasurableSpace.comap_process_pi (fun j => X (g j))]
  refine iSup_le fun j => ?_
  exact le_iSup₂_of_le (g j) ⟨j,rfl⟩ le_rfl

theorem split_tail138 (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    {i k : ℕ} (h : i < k) : IndepFun (X i) (fun ω j => X (j+k) ω) μ := by
  have hd := split_groups138 hm hi (fun _ : Unit => i) (fun j => j+k) (by intros; omega)
  exact hd.comp (measurable_pi_apply ()) measurable_id

theorem split138 (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (F : (ℕ → ℕ) → ℝ) (hf : Measurable F) :
    (∫ ω, (if X 0 ω = 0 ∧ X 1 ω = 0 then F (fun i => X (i+2) ω) else 0) ∂μ) =
      μ.real {ω | X 0 ω = 0 ∧ X 1 ω = 0} * ∫ ω, F (fun i => X (i+2) ω) ∂μ := by
  let E := {ω | X 0 ω = 0 ∧ X 1 ω = 0}
  have he : MeasurableSet E :=
    (measurableSet_eq_fun (hm 0) measurable_const).inter
      (measurableSet_eq_fun (hm 1) measurable_const)
  have hd := split_groups138 hm hi (fun i : Fin 2 => i.val) (fun i => i+2) (by intros; omega)
  let L : (Fin 2 → ℕ) → ℝ := fun s => if s 0 = 0 ∧ s 1 = 0 then 1 else 0
  have hl : Measurable L := measurable_of_countable L
  have h : IndepFun (E.indicator (1 : Ω → ℝ)) (fun ω => F (fun i => X (i+2) ω)) μ := by
    have hh := hd.comp hl hf
    have hleft : L ∘ (fun ω (i : Fin 2) => X i.val ω) = E.indicator (1 : Ω → ℝ) := by
      funext ω
      simp [Function.comp,L,E,Set.indicator]
    rw [hleft] at hh
    exact hh
  have h₁ : Measurable (E.indicator (1 : Ω → ℝ)) := measurable_const.indicator he
  have h₂ : Measurable (fun ω => F (fun i => X (i+2) ω)) :=
    hf.comp (Measurable.of_eval fun i => hm (i+2))
  rw [←integral_indicator_one he,←h.integral_fun_mul_eq_mul_integral
    h₁.aestronglyMeasurable h₂.aestronglyMeasurable]
  simp only [Set.indicator,E,Set.mem_ofPred_eq,Pi.one_apply,ite_mul,one_mul,zero_mul]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.split_groups138
#print axioms PaperB.Overlap107.split_tail138
#print axioms PaperB.Overlap107.split138
