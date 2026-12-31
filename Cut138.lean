module
public import Cells138
public import Space138

@[expose] public section

/-! On the event of simplicity, the first two Poisson likelihood
factors are constants. The remaining product starts at triangles. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset MeasureTheory
set_option maxHeartbeats 1800000

def factor138 (d q : ℕ) := first134 d q *
  exp (-(means125 d 0 * biases125 d q 0) - means125 d 1 * biases125 d q 1)

def truncated138 (d q : ℕ) (f : ℝ → ℝ) (k m : ℕ) (x : ℕ → ℕ) :=
  if ∀ i : Fin k, x i.val < m then
    f (factor138 d q * ∏ i ∈ range k, ratio125 (means125 d (i+2)) (biases125 d q (i+2)) (x i))
  else f 0

theorem measurable_truncated138 (d q : ℕ) (f : ℝ → ℝ) (k m : ℕ) :
    Measurable (truncated138 d q f k m) := by
  let g (x : Fin k → ℕ) :=
    if ∀ i : Fin k, x i < m then
      f (factor138 d q * ∏ i : Fin k,
        ratio125 (means125 d (i.val+2)) (biases125 d q (i.val+2)) (x i))
    else f 0
  let Y (x : ℕ → ℕ) (i : Fin k) := x i.val
  have he : truncated138 d q f k m = g ∘ Y := by
    funext x
    have ht := Fin.prod_univ_eq_prod_range
      (fun i => ratio125 (means125 d (i+2)) (biases125 d q (i+2)) (x i)) k
    simp only [truncated138,g,Function.comp_apply,Y,ht]
  rw [he]
  exact (measurable_of_countable g).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)

private theorem two_factors138 (d q k : ℕ) (x : ℕ → ℕ) (hx : x 0 = 0 ∧ x 1 = 0) :
    first134 d q * (∏ i ∈ range (k+2), ratio125 (means125 d i) (biases125 d q i) (x i)) =
      factor138 d q * ∏ i ∈ range k, ratio125 (means125 d (i+2)) (biases125 d q (i+2)) (x (i+2)) := by
  rw [Nat.add_comm k 2,prod_range_add,←mul_assoc]
  congr 1
  · rw [prod_range_succ,prod_range_one,hx.1,hx.2,factor138,ratio125,ratio125,
      pow_zero,pow_zero,mul_one,mul_one,←exp_add,sub_eq_add_neg]
  exact prod_congr rfl fun i _ => by rw [Nat.add_comm 2 i]

theorem cut138 {d q : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    (hat : ∀ k (x : Fin k → ℕ),
      μ.real {ω | (fun i : Fin k => X i.val ω) = x} = law125 (means125 d) x)
    (f : ℝ → ℝ) (k m : ℕ) :
    poissonTest136 d q f (k+2) (m+1) =
      (∫ ω, (if X 0 ω = 0 ∧ X 1 ω = 0 then
        truncated138 d q f k (m+1) (fun i => X (i+2) ω) else 0) ∂μ) /
        simpleLimit136 (means125 d) := by
  rw [poissonTest136,cells138 hX hat _ _ (by omega : 2 ≤ k+2)]
  apply congrArg (· / simpleLimit136 (means125 d))
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  by_cases h : X 0 ω = 0 ∧ X 1 ω = 0
  · rw [ite_eq_left h,ite_eq_left h,truncated138]
    have he : (∀ i : Fin (k+2), X i.val ω < m+1) ↔ ∀ i : Fin k, X (i.val+2) ω < m+1 := by
      constructor
      · exact fun ht i => ht ⟨i.val+2,by omega⟩
      intro ht i
      rcases (show i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val by omega) with hi|hi|hi
      · rw [hi,h.1]; omega
      · rw [hi,h.2]; omega
      have hh := ht ⟨i.val-2,by omega⟩
      simpa only [Nat.sub_add_cancel hi] using hh
    by_cases hc : ∀ i : Fin (k+2), X i.val ω < m+1
    · rw [ite_eq_left hc,ite_eq_left (he.mp hc)]
      exact congrArg f (two_factors138 d q k (fun i => X i ω) h)
    rw [ite_eq_right hc,ite_eq_right (mt he.mpr hc),mul_zero]
  rw [ite_eq_right h,ite_eq_right h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.measurable_truncated138
#print axioms PaperB.Overlap107.cut138
