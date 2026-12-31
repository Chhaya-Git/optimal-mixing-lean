module
public import Main123
public import Project124

@[expose] public section

/-! The balanced count vanishes off the simple deals after multiplying by the simplicity indicator. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50
variable {V : Type} [Fintype V] {d q m : ℕ} {ε : ℝ}

def cleanCount124 (e : Deals V d m) (σ : Equiv.Perm (V × Fin d)) (q : ℕ) (ε : ℝ) :=
  if Simple (source (e.trans σ)) univ then balancedCount118 e σ q ε else 0

theorem clean_sum124 (e : Deals V d m) (σ : Equiv.Perm (V × Fin d)) (q : ℕ) (ε : ℝ) :
    cleanCount124 e σ q ε = ∑ c : V → Fin q,
      if decorate115 e σ c ∈ singleSet115 V d q (balancedOne118 d q ε) ∧
        Simple (source (e.trans σ)) univ then (1:ℝ) else 0 := by
  rw [cleanCount124,balancedCount118,←sum_boole]
  by_cases hs : Simple (source (e.trans σ)) univ <;> simp [hs]

theorem clean_square124 (e : Deals V d m) (q : ℕ) (ε r : ℝ) :
    (∑ σ, (exp (-r) * cleanCount124 e σ q ε)^2) /
        Fintype.card (Equiv.Perm (V × Fin d)) ≤
      exp (-(2*r)) * moment118 e q ε 2 := by
  rw [moment118,←mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  rw [mul_pow,sq (exp (-r)),←exp_add,show -r + -r = -(2*r) by ring]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [cleanCount124]
  split
  · exact le_rfl
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.clean_sum124
#print axioms PaperB.Overlap107.clean_square124
