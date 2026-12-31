module
public import Fine112

@[expose] public section

/-! Sharp forward estimate for a specified good pair, whether or not
that pair itself has large mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem Scale.forward112 (S : Scale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    remCover111 d I J t b ≤ (1+2*fine112 q ℓ)*covChance111 t (d+1) I J := by
  obtain ⟨N,hn,hn'⟩ := S.draw_number112
  have hcount : ({b.1} : Finset (Fin q)).card + ({b.2} : Finset (Fin q)).card ≤ 8 := by simp
  have he := S.block_loss112 ht hcount (by simpa using hi _ hI) (by simpa using hj _ hJ)
  obtain ⟨hz,hf⟩ := S.delete_precise112 (Nat.le_succ d) hn he
  have hmore := (S.drop112 ht (Nat.le_succ d) (by omega) hi hj).more_cost112 ht
    S.k_ge112 (S.k_pow112 hn') hcount
  have hc := S.refine_cost112 (cov_nn111 ht d I J) hf
    ((block_extra111 ht hz _ _ d N).trans hmore)
  rw [sdiff_singleton_eq_erase,sdiff_singleton_eq_erase,(block_singleton111 t b).2] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (cov_steps111 ht I J (Nat.le_succ d))
    (by unfold fine112; positivity))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.forward112
