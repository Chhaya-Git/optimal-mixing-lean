module
public import Ordinary109

@[expose] public section

/-! One missing column. Author109 is the exact PaperBOneColumn.lean
from the authors' verification at revision 344dcc27. Here its analytic
hypotheses are derived for every retained source. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {i j : Fin q}

theorem Scale.prefactor109 (H : Scale d q ℓ r) {z : ℝ}
    (hz : exp (-r-1/10000) ≤ z) :
    999/1000*exp (-r) ≤
      z * (1-sourceTheta q) * exp (-(1/10000)-2*exp (-(r/200))*(2*r)) := by
  have h₁ : 9999/10000 * exp (-r) ≤ z := by
    rw [sub_eq_add_neg,exp_add] at hz
    refine le_trans ?_ hz
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-(1/10000))]) (exp_pos _).le
  have h₂ : 9999/10000 ≤ 1-sourceTheta q := by linarith only [H.micro_small.1]
  have h₃ : 9998/10000 ≤ exp (-(1/10000)-2*exp (-(r/200))*(2*r)) := by
    linarith only [H.loss109.2,add_one_le_exp (-(1/10000)-2*exp (-(r/200))*(2*r))]
  have hp := (exp_pos _).le.trans hz
  have hw := mul_le_mul h₁ h₂ (by norm_num) hp
  have ha := mul_le_mul hw h₃ (by norm_num)
    (mul_nonneg hp (by linarith only [h₂]))
  linarith only [ha,exp_pos (-r)]

theorem one_column109 (H : Scale d q ℓ r) (he : ℓ = log (d:ℝ))
    (hpos : 0 < Draw84.p d (q-1)) (hs : 0 ≤ Draw84.rate d q)
    (ht : Law t) (ha : Aligned x)
    (hrow : ∀ k ≠ i, |(q:ℝ)*lineRow t k-1| ≤ 50*sourceTheta q)
    (hcol : ∀ j ≠ i, |(q:ℝ)*lineCol t j-1| ≤ 50*sourceTheta q)
    (hcell : ∀ k ≠ i, ∀ j ≠ i, |(q:ℝ)*t (k,j)-R x k j| ≤ 50*sourceTheta q) :
    OneHit d t i r := by
  intro j hj
  let S := (univ.erase i).erase j
  have hk (k) (hk : k ∈ S) := (mem_erase.mp (mem_erase.mp hk).2).1
  have hy (k) (h : k ∈ S) : r/200 ≤ newMean d t j k :=
    ordinary109 H ha (mem_erase.mp h).1 (hrow k (hk k h)) (hcell k (hk k h) j hj)
  obtain ⟨hu,hv⟩ := H.skip109 ht (hcol j hj)
  obtain ⟨hx,hB⟩ := ordinary_budget109 H ht (hcol j hj) S
  have hbase := baseline109 H S (lineRow t) (fun k h => by
    linarith only [(abs_le.mp (hrow k (hk k h))).1])
  have hw := sub_nonneg.mpr H.source_bounds.2.1
  have hθ := H.source_bounds.1
  have hm : 0 ≤ (d:ℝ)*offRow t j := by
    refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    exact single_le_sum (f:=fun k => t (j,k)) (fun _ _ => ht.nn _) (mem_univ j)
  have hp := poisson_delete (d:=d) ht hj hu hw (show 0 ≤ sourceTheta q / 2 by positivity)
  have h := PaperB.OneColumn.one_missing S (x:=oldMean d t) (y:=newMean d t j)
    H.loss109.1 hy hx hB hw (sub_le_self _ hθ.le) hm hpos (pow_nonneg hu.le d) hbase hp
  have hc : PaperB.OneColumn.hit ((d:ℝ)*offRow t j) = coupon d t j := by
    rw [PaperB.OneColumn.hit,coupon,neg_mul]
  rw [hc] at h
  exact (sub_le_sub (mul_le_mul_of_nonneg_right (H.prefactor109 hv)
    (coupon_nonneg ht d j)) (H.tail109 he hs)).trans h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.prefactor109
#print axioms PaperB.Overlap107.one_column109

