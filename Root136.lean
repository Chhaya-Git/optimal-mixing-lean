module
public import Main136

@[expose] public section

/-! The determinant prefactor in the simple graph limit is the positive reciprocal square root. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Matrix
variable {d q : ℕ} {ℓ r : ℝ}

def singleDet136 (d q : ℕ) : ℝ :=
  (1 - ((d:ℝ)-1) • kernel134 q (theta116 d (q-1))).det

theorem Scale.single136 (H : Scale d q ℓ r) :
    first134 d q ^ 2 * singleDet136 d q = 1 := by
  obtain ⟨hq,hd⟩ := H.params134
  let θ := theta116 d (q-1)
  exact H.one_model120.index134 (one_peaks118 hq hd) (one_damped119 hq hd)
    (jump_sym134 θ) (Equiv.refl (oriented134 (@oneN117 q)))
    (transfer134 (@oneN117 q) (jump116 θ)) (fun _ _ => rfl) (right134 q θ)

theorem Scale.root136 (H : Scale d q ℓ r) :
    0 < singleDet136 d q ∧ first134 d q = (√(singleDet136 d q))⁻¹ := by
  have hd := pos_of_mul_pos_right (H.single136.trans_gt zero_lt_one)
    (sq_nonneg (first134 d q))
  refine ⟨hd,?_⟩
  apply (sq_eq_sq₀ H.first134_pos.le (by positivity)).mp
  rw [inv_pow,Real.sq_sqrt hd.le]
  exact eq_inv_of_mul_eq_one_left H.single136

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.single136
#print axioms PaperB.Overlap107.Scale.root136
