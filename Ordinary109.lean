module
public import Survive109
public import Regular109
public import Baseline109
public import PoissonDelete109
public import Tail109

@[expose] public section

/-! Row means after removing column j. Only the ordinary rows are
bounded away from zero. The surviving part of row j can have zero mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {i j k : Fin q}

def oldMean (d : ℕ) (t : Cell q → ℝ) (k : Fin q) :=
  ((1-sourceTheta q)*d)*lineRow t k

def newMean (d : ℕ) (t : Cell q → ℝ) (j k : Fin q) :=
  ((1-sourceTheta q)*d)*(lineRow t k - t (k,j))

theorem ordinary109 (H : Scale d q ℓ r) (ha : Aligned x) (hk : k ≠ j)
    (hn : |(q:ℝ)*lineRow t k-1| ≤ 50*sourceTheta q)
    (hv : |(q:ℝ)*t (k,j)-R x k j| ≤ 50*sourceTheta q) :
    r/200 ≤ newMean d t j k := by
  have hδ : R x k j < 99/100 := lt_of_not_ge fun h => hk (ha k j h)
  have hθ := H.micro_small.1
  have hm : 9/1000 ≤ (q:ℝ)*(lineRow t k - t (k,j)) := by
    linarith only [hθ,hδ,(abs_le.mp hn).1,(abs_le.mp hv).2]
  have hr : 0 < r := by linarith only [H.low]
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul
    (show 9/10 ≤ 1-sourceTheta q by linarith only [hθ]) hm
    (by norm_num) (by linarith only [hθ])) hr.le
  rw [newMean,H.eqn]
  linarith only [hw,hr]

theorem ordinary_budget109 (H : Scale d q ℓ r) (ht : Law t)
    (hj : |(q:ℝ)*lineCol t j-1| ≤ 50*sourceTheta q) (S : Finset (Fin q)) :
    (∀ k ∈ S, newMean d t j k ≤ oldMean d t k) ∧
    ∑ k ∈ S, (oldMean d t k - newMean d t j k) ≤ 2*r := by
  have hw := sub_nonneg.mpr H.source_bounds.2.1
  have hd : 0 ≤ (1-sourceTheta q)*d := by positivity
  refine ⟨fun k _ => mul_le_mul_of_nonneg_left (sub_le_self _ (ht.nn _)) hd,?_⟩
  have ht' : (∑ k ∈ S, t (k,j)) ≤ lineCol t j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ht.nn _
  have hq : (q:ℝ)*lineCol t j ≤ 2 := by
    linarith only [H.theta109.2.1,(abs_le.mp hj).2]
  have hr : 0 ≤ r := by linarith only [H.low]
  have he (k : Fin q) :
      oldMean d t k - newMean d t j k = ((1-sourceTheta q)*d)*t (k,j) := by
    unfold oldMean newMean;ring
  simp_rw [he]
  rw [←mul_sum]
  have hw' : (1-sourceTheta q)*d ≤ (d:ℝ) :=
    mul_le_of_le_one_left (by positivity) (sub_le_self _ H.source_bounds.1.le)
  refine (mul_le_mul hw' ht' (sum_nonneg fun _ _ => ht.nn _) (by positivity)).trans ?_
  rw [H.eqn]
  linarith only [mul_le_mul_of_nonneg_left hq hr]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ordinary109
#print axioms PaperB.Overlap107.ordinary_budget109

