module
public import MissingLip112

@[expose] public section

/-! The Lipschitz estimate for singleton ratios follows from the cost
of dropping one required letter, applied twice. The extra draw in the
denominator is accounted for by monotonicity of coverage. -/
noncomputable section
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1800000
variable {q d : ℕ} {I : Finset (Fin q)} {p : Fin q → ℝ} {i j : Fin q} {K : ℝ}

theorem avoid_bound112 (hK : 1 ≤ K)
    (hdp : ∀ A ⊆ I, ∀ k, chance (d:=d) (needs111 (A.erase k)) p ≤
      K * chance (d:=d) (needs111 A) p)
    (hstep : chance (d:=d) (needs111 I) p ≤ chance (d:=d+1) (needs111 I) p)
    (hi : i ∈ I) (he : i ≠ j) :
    avoid112 p d ((I.erase i).erase j) i ≤
      (K-1)*K*chance (d:=d+1) (needs111 I) p := by
  rw [avoid_eq112,erase_right_comm,insert_erase (mem_erase.mpr ⟨he,hi⟩),mul_assoc]
  have h₁ := hdp (I.erase j) (erase_subset j I) i
  have h₂ := (hdp I Subset.rfl j).trans (mul_le_mul_of_nonneg_left hstep (zero_le_one.trans hK))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hK))
  linarith only [h₁]

theorem singleton_ordered112 (hp : Law p) (hK : 1 ≤ K)
    (hdp : ∀ A ⊆ I, ∀ k, chance (d:=d) (needs111 (A.erase k)) p ≤
      K * chance (d:=d) (needs111 A) p)
    (hstep : chance (d:=d) (needs111 I) p ≤ chance (d:=d+1) (needs111 I) p)
    (hi : i ∈ I) (hj : j ∈ I) (hb : p i ≤ 1/2) (hle : p i ≤ p j) :
    |singletonRatio111 d I p i - singletonRatio111 d I p j| ≤
      (2*d*((K-1)*K))*|p i-p j| := by
  have hk := zero_le_one.trans hK
  by_cases he : i = j
  · subst j
    simp
  have hn : 0 ≤ chance (d:=d+1) (needs111 I) p := by
    refine sum_nonneg fun w _ => ?_
    unfold wordWeight
    split
    · exact prod_nonneg fun _ _ => hp.nn _
    · exact le_rfl
  unfold singletonRatio111
  rcases hn.eq_or_lt with hz|hz
  · rw [←hz,div_zero,div_zero,sub_self,abs_zero]
    have := sub_nonneg.mpr hK
    positivity
  obtain ⟨h₁,h₂⟩ := avoid_lip112 hp (A:=(I.erase i).erase j) (by simp) (by simp) hle hb d
  rw [←sub_div,singleton_diff112 p d hi hj he,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr h₁) hz.le),div_le_iff₀ hz,
    abs_of_nonpos (sub_nonpos.mpr hle),neg_sub]
  exact (h₂.trans (mul_le_mul_of_nonneg_left
    (avoid_bound112 hK hdp hstep hi he)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hle)))).trans_eq (by ring)

theorem singleton_lip112 (hp : Law p) (hK : 1 ≤ K)
    (hdp : ∀ A ⊆ I, ∀ k, chance (d:=d) (needs111 (A.erase k)) p ≤
      K * chance (d:=d) (needs111 A) p)
    (hstep : chance (d:=d) (needs111 I) p ≤ chance (d:=d+1) (needs111 I) p)
    (hi : i ∈ I) (hj : j ∈ I) (hb : p i ≤ 1/2) (hb' : p j ≤ 1/2) :
    |singletonRatio111 d I p i - singletonRatio111 d I p j| ≤
      (2*d*((K-1)*K))*|p i-p j| := by
  rcases le_total (p i) (p j) with h|h
  · exact singleton_ordered112 hp hK hdp hstep hi hj hb h
  · rw [abs_sub_comm,abs_sub_comm (p i)]
    exact singleton_ordered112 hp hK hdp hstep hj hi hb' h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.avoid_bound112
#print axioms PaperB.Overlap107.singleton_ordered112
#print axioms PaperB.Overlap107.singleton_lip112

