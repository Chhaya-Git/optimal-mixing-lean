module
public import Loss112
public import Reverse112
public import RareMix112
public import Witness112

@[expose] public section

/-! Reverse comparison. Only intersections with other required labels
enter the proof. There is no upper bound on unused marginals. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r u : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

theorem Scale.clean112 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J)
    (hr : ∀ i ∈ I.erase b.1, ((q:ℝ)-1)*t (i,b.2) ≤ 1/20)
    (hc : ∀ j ∈ J.erase b.2, ((q:ℝ)-1)*t (b.1,j) ≤ 1/20) :
    (1-(q:ℝ)^(-(2/3):ℝ))*covChance111 t (d+2) I J ≤ remCover111 (d+1) I J t b := by
  refine H.reverse112 ht hi hj hI hJ ?_ ?_
  · intro i h
    refine (witness112 ht I J (fun c => c.1 = i ∧ c.2 ≠ b.2) (i,b.2)).trans ?_
    rw [mul_assoc _ ((q:ℝ)^(-(4/5):ℝ))]
    exact mul_le_mul_of_nonneg_left (H.loss_row112 ht hi hj (mem_erase.mp h).2 (hr i h))
      (mul_nonneg (by positivity) (ht.nn _))
  intro j h
  refine (witness112 ht I J (fun c => c.2 = j ∧ c.1 ≠ b.1) (b.1,j)).trans ?_
  rw [mul_assoc _ ((q:ℝ)^(-(4/5):ℝ))]
  exact mul_le_mul_of_nonneg_left (H.loss_col112 ht hi hj (mem_erase.mp h).2 (hc j h))
    (mul_nonneg (by positivity) (ht.nn _))

theorem Scale.compare_back112 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i ∈ I.erase b.1, (i,b.2) ∉ largeCells t)
    (hc : ∀ j ∈ J.erase b.2, (b.1,j) ∉ largeCells t) :
    (1-(q:ℝ)^(-(2/3):ℝ))*covChance111 (mix111 t u) (d+2) I J ≤
      remCover111 (d+1) I J (mix111 t u) b := by
  have hl : 3/(q:ℝ) ≤ 1/50 := (div_le_iff₀ H.qp).mpr (by linarith only [H.many])
  refine H.clean112 (mix_law111 ht hu) (by rw [row_mix111 ht]; exact hi)
    (by rw [col_mix111 ht]; exact hj) hI hJ ?_ ?_
  · exact fun i h => H.rare_row112 ht hu (hi i (mem_erase.mp h).2) (hr i h)
      ((H.good_mass112 (hj _ hJ)).trans hl)
  exact fun j h => H.rare_col112 ht hu (hj j (mem_erase.mp h).2) (hc j h)
    ((H.good_mass112 (hi _ hI)).trans hl)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.clean112
#print axioms PaperB.Overlap107.Scale.compare_back112
