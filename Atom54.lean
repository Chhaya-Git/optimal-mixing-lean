module
public import Supply54

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48 Moves49 Rates49 Lift52
open SparseS50 SourceB50 SelectS50 Incoming50 BulkB50 JointB50
namespace Background54
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {b u P R T ℓ : ℝ} {x : V} {i : C} {s t : LState G L}


open Cells51
variable (f : LState G L → ℝ)

/-- The mass of the signed-field energy on insufficient backgrounds. -/
def charge (u b T ℓ : ℝ) (i : C) (t : LState G L) :=
  ind (¬enough b T ℓ t i) * av b i t (E f u b i)

lemma atom (hb : 0 < b) (ht : b ≤ T*ℓ)
    (hl : 10 ≤ ℓ) (hr : 1 ≤ R) (hp : R*(1+b) ≤ ℓ)
    (hd : ∀ x, ((G.nb x).card : ℝ) ≤ exp ℓ)
    (u : ℝ) (i : C) (t : LState G L) :
    residual i b t * charge f u b T ℓ i t ≤
      residual i b t * av b i t (fun s => ind (¬Good R ℓ T s) * E f u b i s) := by
  unfold charge
  rw [mul_left_comm, av,← disintegrate,av,← disintegrate i b t (fun s => ind (¬Good R ℓ T s) * E f u b i s),mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases hk : kernel i b s t = 0
  · rw [hk,zero_mul,mul_zero,zero_mul]
  have c : ind (¬enough b T ℓ t i) ≤ ind (¬Good R ℓ T s) := by
    by_cases hg : Good R ℓ T s
    · rw [ind_neg (not_not.mpr (sufficient hb ht hk hl hr hp hd hg))]
      exact ind_nonneg _
    rw [ind_pos hg]
    exact (Copy50.indicator _ _).2
  have e : 0 ≤ E f u b i s := sum_nonneg fun x _ =>
    div_nonneg (sq_nonneg _) (rate_pos hb _ _).le
  rw [mul_left_comm (ind _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c e) (kernel_nn i hb s t)

end Background54
