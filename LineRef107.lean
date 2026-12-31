module
public import Line107

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1400000
variable {q : ℕ} {x : Fin q → Fin q → ℝ}

theorem line_centre (i₀ : Fin q) (p z : Fin q → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i ∈ univ.erase i₀, p i = 1)
    {c b : ℝ} (hc : c^2 ≤ 4)
    (he : ∀ i ∈ univ.erase i₀, ((q:ℝ)-1)*p i-1 + c*(z i-1/q) = b) :
    (∑ i ∈ univ.erase i₀, (√(((q:ℝ)-1)*p i)-1)^2) ≤
    4*∑ i,(z i-1/q)^2 := by
  have hq : 1 ≤ q := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hQ : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hq)
  have hz : ∑ i ∈ univ.erase i₀, (((q:ℝ)-1)*p i-1) = 0 := by
    rw [sum_sub_distrib,←mul_sum,ht,sum_const,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hq,Nat.cast_one]
    ring
  have hb (i : Fin q) (hi : i ∈ univ.erase i₀) :
      (√(((q:ℝ)-1)*p i)-1)^2 ≤ 4*(z i-1/q)^2 + 2*b*(((q:ℝ)-1)*p i-1) := by
    let u := ((q:ℝ)-1)*p i
    have hu : 0 ≤ u := mul_nonneg hQ (hp i)
    have hs : (√u-1)^2 ≤ (u-1)^2 := by
      have h := mul_le_mul_of_nonneg_right (show 1 ≤ (√u+1)^2 by
        linarith only [Real.sqrt_nonneg u,sq_nonneg (√u)]) (sq_nonneg (√u-1))
      rw [←mul_pow,←sq_sub_sq,sq_sqrt hu,one_pow,one_mul] at h
      exact h
    change (√u-1)^2 ≤ 4*(z i-1/q)^2 + 2*b*(u-1)
    have H : c*(z i-1/q) = b-(u-1) := eq_sub_of_add_eq' (he i hi)
    have h := mul_le_mul_of_nonneg_right hc (sq_nonneg (z i-1/q))
    rw [←mul_pow,H] at h
    linarith only [hs,h,sq_nonneg b]
  have h := sum_le_sum (s:=univ.erase i₀) hb
  rw [sum_add_distrib,←mul_sum,←mul_sum,hz,mul_zero,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by norm_num))

theorem ref_row (H : Balanced x) (a : Cell q) (i : Fin q)
    (hi : i ∈ univ.erase a.1) :
    lineRow (ref x a) i = (1/q-x i a.2)/avail x a.1 a.2 := by
  have h : i ≠ a.1 := (mem_erase.mp hi).1
  have he : univ.erase a.2 = univ.filter fun j => j ≠ a.2 := by ext; simp
  rw [←H.row i,←sum_erase_eq_sub (mem_univ a.2),he,sum_filter,sum_div]
  simp [lineRow,ref,compat,cell,h,ite_div]

theorem ref_col (H : Balanced x) (a : Cell q) (j : Fin q)
    (hj : j ∈ univ.erase a.2) :
    lineCol (ref x a) j = (1/q-x a.1 j)/avail x a.1 a.2 := by
  have h : j ≠ a.2 := (mem_erase.mp hj).1
  have he : univ.erase a.1 = univ.filter fun i => i ≠ a.1 := by ext; simp
  rw [←H.col j,←sum_erase_eq_sub (mem_univ a.1),he,sum_filter,sum_div]
  simp [lineCol,ref,compat,cell,h,ite_div]

theorem mzero_ref (H : Balanced x) (hq : (4:ℝ) ≤ q) (a : Cell q) :
    Mzero a (ref x a) ≤
      4*(∑ i, (R x i a.2-1/q)^2)+4*(∑ j, (R x a.1 j-1/q)^2) := by
  have hp : 0 < (q:ℝ) := by linarith
  have hm := positive H a.1 a.2
  have hZ : 1/2 ≤ avail x a.1 a.2 := by
    rw [allowed H]
    have he : 2/(q:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hp];linarith
    linarith only [he,H.nn a.1 a.2]
  let c := ((q:ℝ)-1)/(q*avail x a.1 a.2)
  have hc : c^2 ≤ 4 := by
    have h0 : 0 ≤ c := div_nonneg (by linarith) (by positivity)
    have h1 : c ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_left hZ hp.le]
    exact (pow_le_pow_left₀ h0 h1 2).trans_eq (by norm_num)
  have eq (i j : Fin q) : ((q:ℝ)-1)*((1/q-x i j)/avail x a.1 a.2) - 1 +
      c*(R x i j-1/q) = c-1-c/q := by
    unfold R c
    field_simp
    ring
  have ht := (ref_law H a).total
  rw [Fintype.sum_prod_type] at ht
  unfold Mzero
  apply add_le_add
  · apply line_centre _ (lineRow (ref x a)) _ (fun i => sum_nonneg fun j _ => (ref_law H a).nn _) _ hc
      (b:=c-1-c/q)
    · intro i hi
      rw [ref_row H a i hi]
      exact eq _ _
    · rw [sum_erase_eq_sub (mem_univ _)]
      unfold lineRow
      rw [ht]
      simp [ref,compat]
  · apply line_centre _ (lineCol (ref x a)) _ (fun j => sum_nonneg fun i _ => (ref_law H a).nn _) _ hc
      (b:=c-1-c/q)
    · intro j hj
      rw [ref_col H a j hj]
      exact eq _ _
    · rw [sum_erase_eq_sub (mem_univ _)]
      unfold lineCol
      rw [sum_comm,ht]
      simp [ref,compat]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.line_centre
#print axioms PaperB.Overlap107.mzero_ref
