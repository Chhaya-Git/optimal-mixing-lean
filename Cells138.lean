module
public import Root136

@[expose] public section

/-! The finite Poisson test is an integral on any realization of
the count process with the prescribed finite-dimensional laws. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset MeasureTheory
set_option maxHeartbeats 1900000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ} {a : ℕ → ℝ}

theorem simple_prob138 (hat : ∀ k (x : Fin k → ℕ),
    μ.real {ω | (fun i : Fin k => X i.val ω) = x} = law125 a x) :
    μ.real {ω | X 0 ω = 0 ∧ X 1 ω = 0} = simpleLimit136 a := by
  rw [←simple_limit136,←hat]
  apply congrArg μ.real
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₀,h₁⟩
    funext i
    fin_cases i
    · exact h₀
    exact h₁
  exact fun h => ⟨congrFun h 0,congrFun h 1⟩

theorem cells138 [IsProbabilityMeasure μ] (hX : ∀ i, Measurable (X i))
    (hat : ∀ k (x : Fin k → ℕ), μ.real {ω | (fun i : Fin k => X i.val ω) = x} = law125 a x)
    (t : ℕ → ℝ) (f : ℝ → ℝ) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    finite136 a t f k m = ∫ ω, (if X 0 ω = 0 ∧ X 1 ω = 0 then
      f (if ∀ i : Fin k, X i.val ω < m then
        ∏ i ∈ range k, ratio125 (a i) (t i) (X i ω) else 0) else 0) ∂μ := by
  let Y (ω : Ω) (i : Fin k) := X i.val ω
  let S := {ω | X 0 ω = 0 ∧ X 1 ω = 0}
  let E (x : Fin k → ℕ) := {ω | Y ω = x}
  let g (x : Fin k → ℕ) := if noShort136 x then f (tilt125 a t x) - f 0 else 0
  have hS : MeasurableSet S :=
    ((hX 0) (measurableSet_singleton 0)).inter ((hX 1) (measurableSet_singleton 0))
  have hY : Measurable Y := Measurable.of_eval fun i => hX i.val
  have hE (x : Fin k → ℕ) : MeasurableSet (E x) := hY (measurableSet_singleton x)
  have hg (x : Fin k → ℕ) : Integrable ((E x).indicator fun _ => g x) μ :=
    (integrable_const _).indicator (hE x)
  have h0 : Integrable (S.indicator fun _ => f 0) μ :=
    (integrable_const _).indicator hS
  have hfinite : finite136 a t f k m =
      ∫ ω, S.indicator (fun _ => f 0) ω +
        (∑ x ∈ box125 k m, (E x).indicator (fun _ => g x) ω) ∂μ := by
    rw [integral_add h0 (integrable_finsetSum _ (fun x _ => hg x)),
      integral_indicator_const _ hS,smul_eq_mul,show μ.real S = _ from simple_prob138 hat,
      integral_finsetSum _ (fun x _ => hg x),finite136,cells136]
    refine congrArg (_ + ·) (sum_congr rfl fun x _ => ?_)
    rw [integral_indicator_const _ (hE x),smul_eq_mul,show μ.real (E x) = _ from hat k x]
    simp only [g,mul_ite,mul_zero]
  rw [hfinite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  have hbox : Y ω ∈ box125 k m ↔ ∀ i : Fin k, X i.val ω < m := by
    simp [box125,Fintype.mem_piFinset,Y]
  have he : noShort136 (Y ω) ↔ ω ∈ S := by
    constructor
    · exact fun h => ⟨h ⟨0,by omega⟩ (by simp),h ⟨1,by omega⟩ (by simp)⟩
    rintro ⟨h₀,h₁⟩ i hi
    unfold Y
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with h|h
    · rw [h,h₀]
    rw [h,h₁]
  have ht : tilt125 a t (Y ω) = ∏ i ∈ range k, ratio125 (a i) (t i) (X i ω) :=
    Fin.prod_univ_eq_prod_range (fun i => ratio125 (a i) (t i) (X i ω)) k
  have hzero (x : Fin k → ℕ) (hx : x ≠ Y ω) :
      (E x).indicator (fun _ => g x) ω = 0 :=
    Set.indicator_of_notMem (show ω ∉ E x from Ne.symm hx) _
  by_cases h : Y ω ∈ box125 k m
  · rw [sum_eq_single_of_mem (Y ω) h (fun x _ hx => hzero x hx),
      Set.indicator_of_mem (show ω ∈ E (Y ω) from rfl),ite_eq_left (hbox.mp h)]
    unfold g
    by_cases hs : ω ∈ S
    · rw [Set.indicator_of_mem hs,ite_eq_left (show X 0 ω = 0 ∧ X 1 ω = 0 from hs),ite_eq_left (he.mpr hs),ht]
      ring
    rw [Set.indicator_of_notMem hs,ite_eq_right (show ¬(X 0 ω = 0 ∧ X 1 ω = 0) from hs),ite_eq_right (mt he.mp hs),add_zero]
  rw [sum_eq_zero (fun x hx => hzero x (by rintro rfl; contradiction)),
    add_zero,ite_eq_right (mt hbox.mpr h)]
  by_cases hs : ω ∈ S
  · rw [Set.indicator_of_mem hs,ite_eq_left (show X 0 ω = 0 ∧ X 1 ω = 0 from hs)]
  rw [Set.indicator_of_notMem hs,ite_eq_right (show ¬(X 0 ω = 0 ∧ X 1 ω = 0) from hs)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.simple_prob138
#print axioms PaperB.Overlap107.cells138
