module
public import CouponPrice109

@[expose] public section

/-! Row estimates before averaging. Removing the source column loses
exactly one entry of the row before normalisation. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ} {ℓ r : ℝ}

def rowHell109 (t w : Cell q → ℝ) (j : Fin q) :=
  ∑ k, (√(t (j,k)) - √(w (j,k)))^2

theorem rowHell109_nn (t w : Cell q → ℝ) (j : Fin q) :
    0 ≤ rowHell109 t w j := sum_nonneg fun _ _ => sq_nonneg _

theorem rowHell109_total (t w : Cell q → ℝ) : ∑ j, rowHell109 t w j = hell t w := by
  rw [hell,Fintype.sum_prod_type]
  rfl

theorem coupon_ref109 (B : Balanced x) {a : Cell q} (he : a.1 = a.2)
    {j : Fin q} (hj : j ≠ a.1) :
    1 - R x j j - R x j a.1 ≤ (q:ℝ)*offRow (ref x a) j := by
  have hp : 0 < (q:ℝ) := by linarith only [size B]
  have ht : avail x a.1 a.2 ≤ 1 := by
    have h := single_le_sum (f:=x a.1) (fun k _ => B.nn _ k) (mem_univ a.2)
    rw [B.row] at h
    rw [allowed B]
    linarith only [h,B.nn a.1 a.2,show 2/(q:ℝ) = 2*(1/(q:ℝ)) by ring]
  have hr : ∑ k, R x j k = 1 := by
    unfold R
    rw [←mul_sum,B.row,mul_div_cancel₀ _ hp.ne']
  have hs : ∑ k ∈ (univ.erase j).erase a.1, R x j k = 1 - R x j j - R x j a.1 := by
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨hj.symm,mem_univ _⟩),sum_erase_eq_sub (mem_univ j),hr]
  rw [←hs,offRow_eq,mul_sum]
  have hw := ref_law B a
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset a.1 (univ.erase j))
    (fun k _ _ => mul_nonneg hp.le (hw.nn (j,k))))
  refine sum_le_sum fun k hk => ?_
  have hc : compat a (j,k) := ⟨hj,he ▸ (mem_erase.mp hk).1⟩
  rw [R,ref,ite_eq_left hc,cell]
  exact mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (positive B _ _)).mpr (mul_le_of_le_one_right (B.nn j k) ht)) hp.le

theorem coupon_hell109 {t w : Cell q → ℝ} (ht : Law t) (hw : Law w) (j : Fin q) :
    9/10*offRow w j ≤ offRow t j + 10*rowHell109 t w j := by
  have h (k : Fin q) : 9/10*w (j,k) ≤ t (j,k) + 10*(√(t (j,k))-√(w (j,k)))^2 := by
    linarith only [sq_sqrt (ht.nn (j,k)),sq_sqrt (hw.nn (j,k)),
      sq_nonneg (10*√(t (j,k))-9*√(w (j,k))),sq_nonneg (√(t (j,k))-√(w (j,k)))]
  have he := sum_le_sum (s:=univ.erase j) fun k _ => h k
  rw [sum_add_distrib,←mul_sum,←mul_sum,←offRow_eq,←offRow_eq] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by norm_num)))

theorem coupon_row109 (B : Balanced x) (H : Scale d q ℓ r)
    {a : Cell q} (he : a.1 = a.2) {t : Cell q → ℝ} (ht : Law t)
    {j : Fin q} (hj : j ≠ a.1) :
    1-exp (-(9/10*(r*(1-R x j j)))) ≤
      coupon d t j + (r*R x j a.1 + 10*d*rowHell109 t (ref x a) j) := by
  have hr : 0 ≤ r := by linarith only [H.low]
  have hrj := mul_nonneg hr (show 0 ≤ R x j a.1 from mul_nonneg H.qp.le (B.nn _ _))
  have hz : 0 ≤ offRow t j := by
    rw [offRow_eq]
    exact sum_nonneg fun k _ => ht.nn _
  rw [coupon,neg_mul]
  apply coupon_price109 (mul_nonneg (Nat.cast_nonneg _) hz)
    (add_nonneg hrj (mul_nonneg (by positivity) (rowHell109_nn _ _ _)))
  have h₁ := mul_le_mul_of_nonneg_left (coupon_ref109 B he hj) hr
  rw [←mul_assoc,←H.eqn] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (coupon_hell109 ht (ref_law B a) j)
    (Nat.cast_nonneg (α:=ℝ) d)
  linarith only [h₁,h₂,hrj]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rowHell109_total
#print axioms PaperB.Overlap107.coupon_ref109
#print axioms PaperB.Overlap107.coupon_hell109
#print axioms PaperB.Overlap107.coupon_row109
