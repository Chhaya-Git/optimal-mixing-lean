module
public import Fourier119

@[expose] public section

/-! Exact return mass and its absolute-value upper bound, valid for any law, on any grid finer than the total number of ports. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V : Type} [Fintype C] [Fintype V] {d m : ℕ} {N : C → Finset C}
  {μ : marked118 C d → ℝ}

def returnMass119 (V : Type) [Fintype V] (N : C → Finset C)
    (μ : marked118 C d → ℝ) :=
  ∑ f : V → marked118 C d, if returns118 N f then iid118 μ f else 0

theorem return_eq119 (hm : Fintype.card V*d < m) (N : C → Finset C)
    (μ : marked118 C d → ℝ) :
    (returnMass119 V N μ : ℂ) =
      (∑ a : reps118 N → Fin m,
        series118 N μ (fun b => root119 m (a b)) ^ Fintype.card V) /
        (m:ℂ) ^ Fintype.card (reps118 N) := by
  have h := fourier119 hm N (fun p => (μ p:ℂ))
  unfold returnMass119 iid118
  rw [Complex.ofReal_sum]
  refine Eq.trans (sum_congr rfl fun f _ => ?_) h
  split <;> simp [Complex.ofReal_prod]

theorem return_le119 (hm : Fintype.card V*d < m) (N : C → Finset C)
    (μ : marked118 C d → ℝ) :
    returnMass119 V N μ ≤
      (∑ a : reps118 N → Fin m,
        ‖series118 N μ (fun b => root119 m (a b))‖ ^ Fintype.card V) /
        (m:ℝ) ^ Fintype.card (reps118 N) := by
  refine (le_abs_self _).trans ?_
  rw [←Real.norm_eq_abs,←Complex.norm_real,return_eq119 hm N μ,norm_div,norm_pow,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_pow]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.return_eq119
#print axioms PaperB.Overlap107.return_le119
