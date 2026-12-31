module
public import NegativeCost113

@[expose] public section

/-! Negative terms have the opposite direction of comparison. Away from
large lines use the lower estimate for the missing pair. On a flagged
line discard the term and pay for its baseline explicitly. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q d : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}
variable {ℓ r u : ℝ} {b : Cell q}

theorem Scale.negative113 (H : Scale (d+2) q ℓ r) (ht : Law t)
    (hi : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hj : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hp : 0 < covChance111 (mix111 t u) (d+2) I J)
    (hs : change111 t b ≤ 0) :
    term112 (d+1) I J t u b ≤ baseCell113 (d+2) I J t b +
      tol q/(8*q)*|change111 t b| +
        (if flagged113 t b then tol q/24*|change111 t b| else 0) := by
  let n := ((d+2:ℕ):ℝ)
  let v := exp (-n*lineRow t b.1) * exp (-n*lineCol t b.2)
  let x := change111 t b
  let P := chance (d:=d+1) (pattern111 I J {b.1} {b.2}) (mix111 t u)
  let C := covChance111 (mix111 t u) (d+2) I J
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hnx : n*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn hs
  have hmx := mix_law111 ht hu
  have ht₀ := H.tol_bounds.1
  have hq := H.qp
  obtain ⟨hf,he,hz⟩ := H.negative_cost113 ((lineRow_law ht).nn _)
    ((col_law111 ht).nn _) (hi _ hI) (hj _ hJ)
  change n*v ≤ _ at hf
  change n*v*(fine112 q ℓ + (q:ℝ)^(-(2/3):ℝ)) ≤ _ at he
  rw [baseCell113,axis113,axis113,ite_eq_left hI,ite_eq_left hJ,abs_of_nonpos hs]
  change n*x*P/C ≤ n*x*v + tol q/(8*q)*(-x) + (if flagged113 t b then tol q/24*(-x) else 0)
  by_cases h : flagged113 t b
  · rw [ite_eq_left h]
    have hP : 0 ≤ P := by
      refine sum_nonneg fun _ _ => ?_
      exact ite_nonneg (prod_nonneg fun _ _ => hmx.nn _) le_rfl
    have hneg := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hnx hP) hp.le
    refine hneg.trans ?_
    have hδ : 0 ≤ tol q/(8*q)*(-x) := mul_nonneg (by positivity) (neg_nonneg.mpr hs)
    linarith only [hδ,mul_le_mul_of_nonneg_right hf (show 0 ≤ -x from neg_nonneg.mpr hs)]
  rw [ite_eq_right h,add_zero]
  have hl : 3/(q:ℝ) ≤ 1/50 := (div_le_iff₀ H.qp).mpr (by linarith only [H.many])
  have hm : (1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ))*weight113 (d+2) (mix111 t u) b*C ≤ P := by
    refine H.lower113 hmx (by rw [row_mix111 ht]; exact hi)
      (by rw [col_mix111 ht]; exact hj) hI hJ ?_ ?_
    · exact fun i h' => H.rare_row112 ht hu (hi i (mem_erase.mp h').2)
        (fun hc => h (Or.inl ⟨i,hc⟩)) ((H.good_mass112 (hj _ hJ)).trans hl)
    exact fun j h' => H.rare_col112 ht hu (hj j (mem_erase.mp h').2)
      (fun hc => h (Or.inr ⟨j,hc⟩)) ((H.good_mass112 (hi _ hI)).trans hl)
  have hv : v ≤ weight113 (d+2) (mix111 t u) b := by
    unfold v
    rw [←exp_add,weight113,bothMass111,row_mix111 ht,col_mix111 ht]
    apply exp_le_exp.mpr
    change -n*lineRow t b.1 + -n*lineCol t b.2 ≤ n*_
    linarith only [mul_nonneg hn (hmx.nn b)]
  have hu' : (1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ))*v*C ≤ P :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hz) hp.le).trans hm
  have hbound : n*x*P/C ≤ n*x*((1-fine112 q ℓ-(q:ℝ)^(-(2/3):ℝ))*v) := by
    rw [div_le_iff₀ hp,mul_assoc (n*x)]
    exact mul_le_mul_of_nonpos_left hu' hnx
  exact hbound.trans (by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ -x from neg_nonneg.mpr hs)])

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.negative113
