module
public import Error71

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Scale71
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Moment70
variable {G : Network V} {A B S T : Finset V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}

namespace Shape
variable (h : Shape n d ℓ L v)
include h

theorem control : err n d (sites n d v L) (order ℓ (sites n d v L)) L (1/ℓ) (unitCost v L) ≤
    exp (-size n d ℓ) := by
  refine h.rare.trans (exp_le_exp.mpr (neg_le_neg ?_))
  have h₀ : ScopeH50.scale n d ℓ ≤ (sites n d v L:ℝ) := by
    unfold ScopeH50.scale
    rw [div_le_iff₀ h.hd]
    linarith only [h.kLo,mul_pos h.hn h.hℓ]
  exact (mul_le_mul_of_nonneg_right h₀ h.hℓ.le).trans (Nat.le_ceil _)
end Shape

end Scale71
