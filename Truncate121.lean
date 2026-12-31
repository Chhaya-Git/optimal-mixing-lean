module
public import Dyadic121

@[expose] public section

/-! Uniform control of the omitted part after truncating the weighted sum. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

def truncation121 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
    (J × Bool ≃ V × Fin d) → ∀ L R : ℝ, 2*L ≤ radius117 d M →
    0 < R → 1 ≤ (Fintype.card V:ℝ)*R^2 →
    ball121 V J N M L μ ≤ ball121 V J N M R μ + K * decay120 (Fintype.card V) M R

theorem Model120.truncate (H : Model120 N F D M μ) : truncation121 N M μ := by
  obtain ⟨K,hK,hb⟩ := H.shell
  have hp := H.mp
  have hh : 0 < 1-rho121 M := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hp]))
  refine ⟨K/(1-rho121 M), div_pos hK hh, ?_⟩
  intro V J _ _ _ e L R hL hR h
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L/R) (show (1:ℝ) < 2 by norm_num)
  exact dyadic121 H.law H.mp hK (hb V J e) hL hR h k ((div_lt_iff₀ hR).mp hk).le

theorem Scale.both_truncations121 {q : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r) :
    truncation121 oneN117 (mOne117 q) (oneμ118 d q) ∧
    truncation121 twoN117 (mTwo117 q) (twoμ118 d q) :=
  ⟨H.one_model120.truncate,H.two_model120.truncate⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.truncate
#print axioms PaperB.Overlap107.Scale.both_truncations121
