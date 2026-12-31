module
public import Charge113

@[expose] public section

/-! Aggregate the signed error over the complement of the retained set. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

def errCell113 (I J : Finset (Fin q)) (t : Cell q → ℝ) (b : Cell q) :=
  tol q/(8*q)*|change111 t b| + tol q/24*flaggedCost113 I J t b +
    √q * (change111 t b)^2

theorem errCell_nn113 (I J : Finset (Fin q)) (t : Cell q → ℝ) (b : Cell q) :
    0 ≤ errCell113 I J t b := by
  have hs : 0 ≤ flaggedCost113 I J t b := ite_nonneg (abs_nonneg _) le_rfl
  unfold errCell113 tol
  positivity

theorem Scale.err_sum113 (H : Scale d q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hne : largeCells t ≠ ∅) :
    ∑ b, errCell113 I J t b ≤
      tol q/q * ((largeCells t).card:ℝ) + √q * deltaSq t := by
  have hn : (1:ℝ) ≤ (largeCells t).card := by
    exact_mod_cast (show 1 ≤ (largeCells t).card from card_pos.mpr (nonempty_iff_ne_empty.mpr hne))
  have hτ := H.tol_bounds.1
  have hq := H.qp
  simp only [errCell113,sum_add_distrib,←mul_sum]
  refine add_le_add ?_ le_rfl
  refine (add_le_add (mul_le_mul_of_nonneg_left (total_abs113 ht)
    (show 0 ≤ tol q/(8*q) by positivity))
    (mul_le_mul_of_nonneg_left (H.flagged113_le ht hi hj)
      (show 0 ≤ tol q/24 by positivity))).trans ?_
  field_simp
  linarith only [hn]

theorem heavy_base113 (d : ℕ) (hb : b ∈ heavy112 I J t) :
    0 ≤ baseCell113 d I J t b := by
  obtain ⟨_,hi,hj,h⟩ := mem_filter.mp hb
  have hs : 0 ≤ slope111 d t b := mul_nonneg (Nat.cast_nonneg _) h.le
  rw [baseCell113,axis113,axis113,ite_eq_left hi,ite_eq_left hj]
  exact mul_nonneg hs (mul_nonneg (exp_pos _).le (exp_pos _).le)

theorem outside113 (d : ℕ) (u : ℝ) (hb : ¬ (b.1 ∈ I ∧ b.2 ∈ J)) :
    term112 d I J t u b = 0 ∧ baseCell113 (d+1) I J t b = 0 := by
  constructor
  · have hx : ¬ ({b.1} ⊆ I ∧ {b.2} ⊆ J) := by simpa using hb
    rw [term112,impossible_pattern111 hx,mul_zero,zero_div]
  by_cases hi : b.1 ∈ I
  · have hj : b.2 ∉ J := fun h => hb ⟨hi,h⟩
    simp [baseCell113,axis113,hj]
  simp [baseCell113,axis113,hi]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.err_sum113
#print axioms PaperB.Overlap107.heavy_base113
#print axioms PaperB.Overlap107.outside113
