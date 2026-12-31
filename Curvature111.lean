module
public import SubBudget111
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! An upper bound on the second derivative of the coverage probability
controls the increase of its logarithmic slope. The square in the
quotient rule can only decrease the latter derivative. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}
variable {H : ℝ → ℝ} {K : ℝ}

theorem curvature_linear111
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (fun v => marked111 (d:=d) (cover111 I J) t v) (H u) u)
    (hp : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 < chance (d:=d) (cover111 I J) (mix111 t u))
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, H u ≤ K * chance (d:=d) (cover111 I J) (mix111 t u))
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    subsetSlope111 d I J t u ≤ subsetSlope111 d I J t 0 + K*u := by
  let p (v : ℝ) := chance (d:=d) (cover111 I J) (mix111 t v)
  let m (v : ℝ) := marked111 (d:=d) (cover111 I J) t v
  let L := subsetSlope111 d I J t
  let G (v : ℝ) := (H v * p v - m v * m v) / (p v)^2
  have hG (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : HasDerivAt L (G v) v :=
    (hd v hv).fun_div (marked_deriv111 (d:=d) (cover111 I J) t v) (hp v hv).ne'
  have hK (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) : G v ≤ K := by
    have h₀ : 0 < p v := hp v hv
    have h₁ : H v ≤ K*p v := hb v hv
    apply (div_le_iff₀ (pow_pos h₀ 2)).mpr
    linarith only [mul_le_mul_of_nonneg_right h₁ h₀.le,sq_nonneg (m v)]
  rcases hu.1.eq_or_lt with h0|h0
  · rw [←h0,mul_zero,add_zero]
  have hsub : Set.Icc 0 u ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc le_rfl hu.2
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope L G h0
    (fun z hz => (hG z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => hG z (hsub (Set.Ioo_subset_Icc_self hz)))
  have h := hK v (hsub (Set.Ioo_subset_Icc_self hv))
  rw [he,sub_zero,div_le_iff₀ h0] at h
  change L u ≤ L 0 + K*u
  linarith only [h]

theorem curvature111
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (fun v => marked111 (d:=d) (cover111 I J) t v) (H u) u)
    (hp : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 < chance (d:=d) (cover111 I J) (mix111 t u))
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, H u ≤ K * chance (d:=d) (cover111 I J) (mix111 t u))
    (hK : 0 ≤ K) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    subsetSlope111 d I J t u ≤ subsetSlope111 d I J t 0 + K :=
  (curvature_linear111 hd hp hb hu).trans
    (add_le_add le_rfl (mul_le_of_le_one_right hK hu.2))

theorem curvature_budget111 {a : Cell q}
    (hI : I ⊆ univ.erase a.1) (hJ : J ⊆ univ.erase a.2)
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (fun v => marked111 (d:=d) (cover111 I J) t v) (H u) u)
    (hp : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 < chance (d:=d) (cover111 I J) (mix111 t u))
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, H u ≤ K * chance (d:=d) (cover111 I J) (mix111 t u))
    (hK : 0 ≤ K)
    (hprice : subsetSlope111 d I J t 0 + K + subsetRatio111 d I J t 0 ≤ price111 a t) :
    SubsetBudget111 d a t := by
  refine ⟨I,J,hI,hJ,∅,by simp,fun u hu => ?_⟩
  rw [sum_empty,mul_zero,zero_add]
  exact (add_le_add (curvature111 hd hp hb hK (Set.Ioo_subset_Icc_self hu)) le_rfl).trans hprice

end PaperB.Overlap107
#print axioms PaperB.Overlap107.curvature_linear111
#print axioms PaperB.Overlap107.curvature111
#print axioms PaperB.Overlap107.curvature_budget111
