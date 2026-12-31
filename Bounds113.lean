module
public import Sand113

@[expose] public section

/-! Explicit upper and lower bounds on the same singleton event. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem Scale.upper113 (H : Scale (d+1) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) t ≤
      (1+4*fine112 q ℓ)*weight113 (d+1) t b * covChance111 t (d+1) I J := by
  have hp := (H.power113 (b:=b) ht (hi _ hI) (hj _ hJ)).2
  have hf := H.forward112 (b:=b) ht hi hj hI hJ
  have he : 0 ≤ weight113 (d+1) t b := (exp_pos _).le
  have hn : 0 ≤ fine112 q ℓ := by unfold fine112; positivity
  have hc : (1+fine112 q ℓ)*(1+2*fine112 q ℓ) ≤ 1+4*fine112 q ℓ := by
    linarith only [mul_le_mul_of_nonneg_right H.fine_bounds112.2 hn]
  rw [pattern_cond_all111 ht d hI hJ]
  refine (mul_le_mul hp hf (remCover_nn111 ht d I J b) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc he) (cov_nn111 ht _ _ _))
  ring

theorem Scale.lower113 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J)
    (hr : ∀ i ∈ I.erase b.1, ((q:ℝ)-1)*t (i,b.2) ≤ 1/20)
    (hc : ∀ j ∈ J.erase b.2, ((q:ℝ)-1)*t (b.1,j) ≤ 1/20) :
    (1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ))*weight113 (d+2) t b * covChance111 t (d+2) I J ≤
      chance (d:=d+1) (pattern111 I J {b.1} {b.2}) t := by
  have hp := (H.power113 (b:=b) ht (hi _ hI) (hj _ hJ)).1
  have hf := H.clean112 (b:=b) ht hi hj hI hJ hr hc
  have he : 0 ≤ weight113 (d+2) t b := (exp_pos _).le
  have hn : 0 ≤ fine112 q ℓ := by unfold fine112; positivity
  have hu : 0 ≤ 1-fine112 q ℓ := by linarith only [H.fine_bounds112.2]
  have hs : 1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ) ≤ (1-fine112 q ℓ)*(1-(q:ℝ)^(-(2/3):ℝ)) := by
    linarith only [mul_nonneg hn (show 0 ≤ (q:ℝ)^(-(2/3):ℝ) by positivity)]
  rw [pattern_cond_all111 ht (d+1) hI hJ]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs he)
    (cov_nn111 ht _ _ _)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hf (mul_nonneg hu he)).trans
    (mul_le_mul_of_nonneg_right hp (remCover_nn111 ht _ _ _ _)))
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.upper113
#print axioms PaperB.Overlap107.Scale.lower113
