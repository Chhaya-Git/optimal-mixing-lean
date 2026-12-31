module
public import Taylor117
public import Row117

@[expose] public section

/-! Entropy deficit on the allowed oriented edges. The linear terms
vanish because the perturbation of the uniform law has zero sum. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

theorem edge_bound117 {C : Type} [Fintype C] {N : C → Finset C} {y : C → C → ℝ}
    {M η : ℝ} (hM : 0 < M) (hη : 0 < η) (hη1 : η ≤ 1/2)
    (hy : Law (fun p : C × C => y p.1 p.2))
    (hoff : ∀ i j, j ∉ N i → y i j = 0)
    (hz : (∑ i, rowMass117 N (fun i j => y i j - 1/M) i) = 0)
    (hc : ∀ i j, j ∈ N i → |M*(y i j - 1/M)| ≤ η/4) :
    log M - entropy (fun p : C × C => y p.1 p.2) ≤
      (1+η)*M*normSq117 N (fun i j => y i j - 1/M)/2 := by
  let x (i j : C) := y i j - 1/M
  have he (p : C × C) : y p.1 p.2 * log (M*y p.1 p.2) =
      y p.1 p.2 * log M + y p.1 p.2 * log (y p.1 p.2) := by
    by_cases h : y p.1 p.2 = 0
    · simp [h]
    rw [log_mul hM.ne' h,mul_add]
  have hk : log M - entropy (fun p : C × C => y p.1 p.2) =
      ∑ i, ∑ j ∈ N i, y i j * log (M*y i j) := by
    refine Eq.trans (b := ∑ p : C × C, y p.1 p.2 * log (M*y p.1 p.2)) ?_ ?_
    · simp only [he,sum_add_distrib,←sum_mul,hy.total,one_mul,entropy,sub_neg_eq_add]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => (sum_subset (subset_univ _) ?_).symm
    intro j _ hj
    simp [hoff i j hj]
  have ht (i j : C) (hj : j ∈ N i) :
      y i j*log (M*y i j) ≤ x i j + ((1+η)*M/2)*(x i j)^2 := by
    have h := log_bound117 hη hη1 (hc i j hj)
    have hid : 1+M*(y i j-1/M) = M*y i j := by
      rw [mul_sub,mul_div_cancel₀ _ hM.ne']
      ring
    rw [hid] at h
    apply le_of_mul_le_mul_left _ hM
    unfold x
    linarith only [h]
  rw [hk]
  refine (sum_le_sum fun i _ => sum_le_sum (ht i)).trans_eq ?_
  simp only [sum_add_distrib,←mul_sum]
  change (∑ i, ∑ j ∈ N i, x i j) = 0 at hz
  rw [hz,zero_add]
  change (1+η)*M/2*normSq117 N x = (1+η)*M*normSq117 N x/2
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.edge_bound117
