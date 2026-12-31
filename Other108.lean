module
public import Cells107
public import Gibbs107

@[expose] public section

/-! The unmatched rows pay a logarithmic cost for each matched-column
entry and a smaller cost on their remaining mass. The comparison law
below is a mixture of the uniform law, the uniform law off the selected
columns, and a point mass at a largest entry. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q : ℕ} {x : Fin q → Fin q → ℝ}

/-- Keep the maximum separate from the other two classes.
Overlaps of the three components of the mixture can only help. -/
theorem entropy_partition108 {p : Fin q → ℝ} (hp : Law p)
    (T : Finset (Fin q)) (k : Fin q) (hb : 0 < Tᶜ.card) :
    entropy p ≤ log 3 + (1-p k)*log (Tᶜ.card:ℝ) + log (q:ℝ)*(∑ j ∈ T, p j) := by
  let b := (Tᶜ.card:ℝ)
  have hb' : 0 < b := Nat.cast_pos.mpr hb
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)
  have hb₀ : 0 ≤ log b := log_nonneg (by unfold b; exact_mod_cast hb)
  have hq₀ : 0 ≤ log (q:ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ q from lt_of_le_of_lt (Nat.zero_le k.val) k.isLt))
  let w : Fin q → ℝ := fun j =>
    1/(q:ℝ) + (if j = k then 1 else 0) + (if j ∈ Tᶜ then 1/b else 0)
  have lower (j) : 1/(q:ℝ) ≤ w j := by
    unfold w
    split_ifs <;> linarith only [show 0 ≤ 1/b by positivity]
  have hpos (j) : 0 < w j := lt_of_lt_of_le (by positivity) (lower j)
  have total : ∑ j, w j = 3 := by
    unfold w
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
      mul_div_cancel₀ _ hq.ne',sum_ite_eq',ite_eq_left (mem_univ k),Fintype.sum_ite_mem,
      sum_const,nsmul_eq_mul]
    change 1 + 1 + b*(1/b) = 3
    rw [mul_div_cancel₀ _ hb'.ne']
    norm_num
  have bound (j) : ((if j = k then p j else 0)-p j)*log b -
      log (q:ℝ)*(if j ∈ T then p j else 0) ≤ p j*log (w j) := by
    have h := hp.nn j
    by_cases hj : j = k
    · have hw : 1 ≤ w j := by
        unfold w
        rw [ite_eq_left hj]
        split_ifs <;> linarith only [show 0 ≤ 1/b by positivity,show 0 ≤ 1/(q:ℝ) by positivity]
      rw [ite_eq_left hj,sub_self,zero_mul]
      exact le_trans (sub_nonpos.mpr (mul_nonneg hq₀ (by split;exact h;exact le_rfl)))
        (mul_nonneg h (log_nonneg hw))
    rw [ite_eq_right hj]
    by_cases hT : j ∈ T
    · have hw := log_le_log (by positivity) (lower j)
      rw [one_div,log_inv] at hw
      rw [ite_eq_left hT]
      linarith only [mul_le_mul_of_nonneg_left hw h,mul_nonneg h hb₀]
    · have hw : 1/b ≤ w j := by
        unfold w
        rw [ite_eq_left (mem_compl.mpr hT),ite_eq_right hj]
        linarith only [show 0 ≤ 1/(q:ℝ) by positivity]
      have he := log_le_log (by positivity) hw
      rw [one_div,log_inv] at he
      rw [ite_eq_right hT]
      linarith only [mul_le_mul_of_nonneg_left he h]
  have ht := gibbs hp (fun j => (hpos j).le) (fun j _ => hpos j)
  rw [total] at ht
  have h := sum_le_sum (s:=univ) fun j _ => bound j
  rw [sum_sub_distrib,←sum_mul,sum_sub_distrib,sum_ite_eq',ite_eq_left (mem_univ k),
    hp.total,←mul_sum,Fintype.sum_ite_mem] at h
  change entropy p ≤ log 3 + (1-p k)*log b + _
  linarith only [ht,h]

/-- The largest row entry also bounds the squared Euclidean norm.
The unmatched hypothesis guarantees a nonempty complementary palette. -/
theorem unmatched108 (H : Balanced x) {i : Fin q} (hi : i ∉ J x) {ℓ r : ℝ}
    (hl : 10^36 ≤ ℓ) (hr : 99/100*ℓ ≤ r) (hq : log (q:ℝ) ≤ ℓ)
    (hb : ((J x)ᶜ.card:ℝ) ≤ (q:ℝ)^(9/10:ℝ)) :
    entropy (R x i) - r/2*(1 - ∑ j, (R x i j)^2) ≤
      41/100*ℓ + ℓ * ∑ j ∈ J x, R x i j := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have hrow : Law (R x i) := by
    refine ⟨fun j => mul_nonneg hp.le (H.nn i j),?_⟩
    unfold R
    rw [←mul_sum,H.row,mul_div_cancel₀ _ hp.ne']
  obtain ⟨k,_,hk⟩ := exists_max_image univ (R x i) ⟨i,mem_univ _⟩
  have hmax : ∑ j, (R x i j)^2 ≤ R x i k := by
    calc
      _ ≤ ∑ j, R x i j * R x i k := sum_le_sum fun j hj => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (hk j hj) (hrow.nn j)
      _ = _ := by rw [←sum_mul,hrow.total,one_mul]
  have hk₁ : R x i k ≤ 1 :=
    (single_le_sum (f:=R x i) (fun j _ => hrow.nn j) (mem_univ k)).trans_eq hrow.total
  have h₀ : 0 < (J x)ᶜ.card := card_pos.mpr ⟨i,mem_compl.mpr hi⟩
  have ht : log ((J x)ᶜ.card:ℝ) ≤ 9/10*ℓ := by
    have hw := log_le_log (Nat.cast_pos.mpr h₀) hb
    rw [log_rpow hp] at hw
    linarith only [hw,hq]
  have hl₀ : 0 ≤ ℓ := by linarith only [hl]
  have hr₀ : 0 ≤ r := by linarith only [hr,hl₀]
  have hmass : 0 ≤ ∑ j ∈ J x, R x i j := sum_nonneg fun j _ => hrow.nn j
  have he := entropy_partition108 hrow (J x) k h₀
  linarith only [he,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hk₁),
    mul_le_mul_of_nonneg_right hq hmass, mul_le_mul_of_nonneg_left hmax hr₀,
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hk₁),mul_nonneg hl₀ (hrow.nn k),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),hl]

/-- The mass from unmatched rows to a matched column is off its diagonal. -/
theorem other_mass108 (H : Balanced x) :
    (∑ i ∈ (J x)ᶜ, ∑ j ∈ J x, R x i j) ≤ ∑ j ∈ J x, (1-R x j j) := by
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  have he : ∑ i, R x i j = 1 := by
    unfold R
    rw [←mul_sum,H.col,mul_div_cancel₀ _ (by linarith only [size H] : (q:ℝ) ≠ 0)]
  have hs : (J x)ᶜ ⊆ univ.erase j := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => (mem_compl.mp hi) (e.symm ▸ hj),mem_univ _⟩
  refine (sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (H.nn i j))).trans_eq ?_
  exact eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ j)).trans he)

theorem other_sum108 (H : Balanced x) {ℓ r : ℝ}
    (hl : 10^36 ≤ ℓ) (hr : 99/100*ℓ ≤ r) (hq : log (q:ℝ) ≤ ℓ)
    (hb : ((J x)ᶜ.card:ℝ) ≤ (q:ℝ)^(9/10:ℝ)) :
    (∑ i ∈ (J x)ᶜ, (entropy (R x i) - r/2*(1 - ∑ j, (R x i j)^2))) ≤
      41/100*ℓ*((J x)ᶜ.card:ℝ) + ℓ * ∑ j ∈ J x, (1-R x j j) := by
  have h := sum_le_sum (s:=(J x)ᶜ) fun i hi => unmatched108 H (mem_compl.mp hi) hl hr hq hb
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,mul_comm ((J x)ᶜ.card:ℝ)] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (other_mass108 H) (by linarith)))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.entropy_partition108
#print axioms PaperB.Overlap107.unmatched108
#print axioms PaperB.Overlap107.other_mass108
#print axioms PaperB.Overlap107.other_sum108
