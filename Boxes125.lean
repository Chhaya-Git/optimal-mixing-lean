module
public import Main116

@[expose] public section

/-! Limits of finite count boxes and of the exponential factors for
successive cycle lengths. -/
noncomputable section
namespace PaperB.Overlap107
open Finset Filter

def box125 (k n : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => Finset.range n

theorem box_limit125 {k : ℕ} (g : Fin k → ℕ → ℝ) (G : Fin k → ℝ)
    (h : ∀ i, HasSum (g i) (G i)) :
    Tendsto (fun n => ∑ x ∈ box125 k n, ∏ i, g i (x i)) atTop (nhds (∏ i, G i)) := by
  simp only [box125,Finset.sum_prod_piFinset]
  exact tendsto_finsetProd (f := fun i n => ∑ j ∈ range n, g i j) univ
    (fun i _ => (h i).tendsto_sum_nat)

theorem exp_partial125 {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun k => ∏ i : Fin k, Real.exp (f i.val)) atTop
      (nhds (Real.exp (∑' n, f n))) := by
  simp only [←Real.exp_sum,Fin.sum_univ_eq_sum_range]
  exact hf.hasSum.tendsto_sum_nat.rexp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.box_limit125
#print axioms PaperB.Overlap107.exp_partial125
