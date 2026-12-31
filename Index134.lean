module
public import Center134

@[expose] public section

/-! Transfer the determinant along an equivalence. This also changes the inferred enumeration of a fixed index type. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Matrix

theorem Model120.index134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) (hs : ∀ i j, F i j = F j i)
    {B : Type} [Fintype B] [DecidableEq B] (e : B ≃ oriented134 N)
    (T : Matrix B B ℝ) (he : ∀ i j, T i j = transfer134 N F (e i) (e j))
    (ht : T * uniform134 B = uniform134 B) :
    (constant134 N M μ)^2 * (1 - ((d:ℝ)-1) • (T - uniform134 B)).det = 1 := by
  have : Nonempty B := H.nonempty134.map e.symm
  have heq : denominator134 N F d M = 2 * (1 - ((d:ℝ)-1) • (T - uniform134 B)).det := by
    rw [←rank134 T d ht,denominator134,←det_submatrix_equiv_self e]
    congr 1
    ext i j
    simp only [submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq,Matrix.smul_apply,smul_eq_mul,uniform134,Matrix.of_apply,
      Fintype.card_congr e,H.size134,mul_one_div,he]
  have h := H.den134 hp hd hs
  rw [heq] at h
  linarith only [h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.index134
