module
public import Sum113
public import Negative113
public import Positive113
public import Baseline113

@[expose] public section

/-! Combine the two one-sided estimates on the complement of the
retained cells. The linear contribution is summed with its sign. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r u : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {a : Cell q}

theorem Scale.collect113 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hne : largeCells t ≠ ∅)
    (hbase : (∑ b, baseCell113 (d+2) I J t b) ≤ tol q/2 * Mzero a t)
    (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hprob : 0 < covChance111 (mix111 t u) (d+2) I J) :
    (∑ b ∈ (heavy112 I J t)ᶜ, term112 (d+1) I J t u b) ≤
      tol q/q * ((largeCells t).card:ℝ) + tol q/2 * Mzero a t + √q * deltaSq t := by
  have hb : (∑ b ∈ (heavy112 I J t)ᶜ, baseCell113 (d+2) I J t b) ≤ tol q/2 * Mzero a t := by
    rw [←sum_compl_add_sum (heavy112 I J t)] at hbase
    exact (le_add_of_nonneg_right
      (sum_nonneg fun _ h => heavy_base113 _ h)).trans hbase
  have he := (sum_le_sum_of_subset_of_nonneg (subset_univ (heavy112 I J t)ᶜ)
    (fun b _ _ => errCell_nn113 I J t b)).trans (H.err_sum113 ht hi hj hne)
  refine le_trans ?_ ((add_le_add hb he).trans_eq (by ring))
  rw [←sum_add_distrib]
  refine sum_le_sum fun b h => ?_
  by_cases hreq : b.1 ∈ I ∧ b.2 ∈ J
  · rcases lt_or_ge 0 (change111 t b) with hp|hn
    · have hx : b ∉ largeCells t :=
        fun hl => mem_compl.mp h (mem_filter.mpr ⟨hl,hreq.1,hreq.2,hp⟩)
      refine (H.positive113 ht hi hj hreq.1 hreq.2 hu hprob hx hp).trans ?_
      have hf : 0 ≤ flaggedCost113 I J t b := ite_nonneg (abs_nonneg _) le_rfl
      have hτ := H.tol_bounds.1
      unfold errCell113
      linarith only [mul_nonneg (show 0 ≤ tol q/24 by positivity) hf]
    refine (H.negative113 ht hi hj hreq.1 hreq.2 hu hprob hn).trans ?_
    simp only [errCell113,flaggedCost113,hreq.1,hreq.2,true_and,mul_ite,mul_zero]
    linarith only [mul_nonneg (sqrt_nonneg (q:ℝ)) (sq_nonneg (change111 t b))]
  obtain ⟨h₁,h₂⟩ := outside113 (t:=t) (d+1) u hreq
  rw [h₁,h₂,zero_add]
  exact errCell_nn113 _ _ _ _

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.collect113
