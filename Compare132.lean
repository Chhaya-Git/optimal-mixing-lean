module
public import Uniform132

@[expose] public section

/-! Replace the factorials throughout the central expectation by an exponential of a quadratic. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}

def gaussian132 (V : Type) [Fintype V] (N : C → Finset C)
    (M : ℝ) (μ : marked118 C d → ℝ) :=
  ∑ f : V → marked118 C d, if returns118 N f ∧
      close117 N M (centre115 f) (words115 f) (window117 (Fintype.card V)) then
    iid118 μ f * exp (gaussianLog132 N M f) else 0

theorem log_compare132 {w g η : ℝ} (hw : 0 < w) (he : |log w - g| < η) :
    |w - exp g| ≤ (exp η - 1) * w := by
  have hl := abs_lt.mp he
  have hu : exp g ≤ exp η * w := by
    rw [←exp_log hw,←exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hb : (2-exp η)*w ≤ exp g := by
    have h : 2-exp η ≤ exp (-η) := by linarith [add_one_le_exp η,add_one_le_exp (-η)]
    refine (mul_le_mul_of_nonneg_right h hw.le).trans ?_
    rw [←exp_log hw,←exp_add]
    exact exp_le_exp.mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem Model120.compare132 (H : Model120 N F D M μ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → n₀ ≤ Fintype.card V →
      |localMean118 V J N M μ - gaussian132 V N M μ| ≤
        (exp η - 1) * localMean118 V J N M μ := by
  obtain ⟨n₀,ht⟩ := H.uniform132 hη
  refine ⟨n₀,?_⟩
  intro V J _ _ _ e hV
  unfold localMean118 gaussian132
  rw [←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
  split
  · rename_i hf
    rcases ((iid_law118 H.law).nn f).eq_or_lt with hzero|hpos
    · simp only [←hzero,zero_mul,sub_self,abs_zero,mul_zero,le_refl]
    have hv : ∀ v i, (f v).2 i ∈ N (f v).1 := by
      intro v
      apply H.legal
      exact (H.law.nn _).lt_of_ne fun hh => hpos.ne' (prod_eq_zero (mem_univ v) hh.symm)
    have hw := mul_pos (pow_pos H.mp (Fintype.card J)) (weight_pos120 J N f)
    have hl := log_compare132 hw (ht V J e hV f hv hf.1 hf.2)
    rw [←mul_sub,abs_mul,abs_of_pos hpos,mul_left_comm (exp η - 1)]
    exact mul_le_mul_of_nonneg_left hl hpos.le
  simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.log_compare132
#print axioms PaperB.Overlap107.Model120.compare132
