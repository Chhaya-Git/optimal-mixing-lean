module
public import EqualBonf108

@[expose] public section

/-! The remaining input for the column estimate is a one-column lower bound.
The contribution from all pairs is quadratic in the total coupon weight. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1700000
variable {q d : ℕ} {t : Cell q → ℝ} {r ε : ℝ} {i : Fin q}

def couponSum (d : ℕ) (t : Cell q → ℝ) (i : Fin q) :=
  ∑ j ∈ univ.erase i, coupon d t j

theorem couponSum_nonneg (ht : Law t) (d : ℕ) (i : Fin q) : 0 ≤ couponSum d t i :=
  sum_nonneg fun j _ => coupon_nonneg ht d j

theorem pair_sum (ht : Law t) (hq : 8 ≤ q) (hr : 300 ≤ r) (hd : (d:ℝ) = r*q)
    (hε : ε ≤ 1) (hε' : r*ε ≤ 1)
    (hcol : ∀ j ≠ i, |(q:ℝ)*lineCol t j - 1| ≤ ε) :
    (∑ j ∈ univ.erase i, ∑ k ∈ (univ.erase i).erase j,
      chance (d:=d) (rowsWithout i {j,k}) t) / Draw84.p d (q-1) ≤
      288*(exp (-r)*couponSum d t i)^2 := by
  have h (j : Fin q) (hj : j ∈ univ.erase i) :
      (∑ k ∈ (univ.erase i).erase j, chance (d:=d) (rowsWithout i {j,k}) t) /
        Draw84.p d (q-1) ≤
      288*exp (-2*r)*coupon d t j*couponSum d t i := by
    have hji := (mem_erase.mp hj).1
    rw [sum_div,couponSum,mul_sum]
    refine le_trans (b:=∑ k ∈ (univ.erase i).erase j,
      288*exp (-2*r)*coupon d t j*coupon d t k) (sum_le_sum ?_) ?_
    · intro k hk
      obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
      have hki := (mem_erase.mp hk').1
      exact two_missed_scaled ht hq hr hd hji.symm hki.symm hkj.symm hε hε'
        (hcol j hji) (hcol k hki)
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ =>
      mul_nonneg (mul_nonneg (by positivity) (coupon_nonneg ht d j)) (coupon_nonneg ht d k)
  rw [sum_div]
  refine (sum_le_sum h).trans_eq ?_
  rw [← sum_mul,←mul_sum,show -2*r = -r + -r by ring,exp_add]
  unfold couponSum
  ring

/-- Reduction of the log ratio to the one-column estimates. -/
theorem bound_from_single (ht : Law t) (hq : 8 ≤ q) (hr : 300 ≤ r) (hd : (d:ℝ) = r*q)
    (hε : ε ≤ 1) (hε' : r*ε ≤ 1) (hcol : ∀ j ≠ i, |(q:ℝ)*lineCol t j - 1| ≤ ε)
    (hp : 0 < chance (d:=d) (valid (i,i)) t)
    {c err : ℝ}
    (hone : ∀ j ≠ i, c*exp (-r)*coupon d t j - err ≤
      chance (d:=d) (rowsWithout i {j}) t / Draw84.p d (q-1)) :
    log (chance (d:=d) (valid (i,i)) t / Draw84.p d (q-1)) ≤
      -c*(exp (-r)*couponSum d t i) + 288*(exp (-r)*couponSum d t i)^2 +
      ((q:ℝ)-1)*err := by
  have hd' : q-1 ≤ d := by
    have hu : 300*(q:ℝ) ≤ d := by rw [hd]; exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
    have hv : 300*q ≤ d := by exact_mod_cast hu
    omega
  have h₀ : 0 < Draw84.p d (q-1) := Draw84.p_pos (by omega) hd'
  have hs := sum_le_sum (s:=univ.erase i) fun j hj => hone j (mem_erase.mp hj).1
  rw [sum_sub_distrib,←mul_sum,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,←sum_div] at hs
  have hb := div_le_div_of_nonneg_right (row_bonferroni ht d i) h₀.le
  rw [add_div,add_div] at hb
  have hcard : (univ.erase i).card = q-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hrow : rowHit t d (univ.erase i) / Draw84.p d (q-1) ≤ 1 := by
    apply (div_le_one h₀).mpr
    have he := rowHit_uniform ht d (R:=univ.erase i) (card_pos.mp (by rw [hcard]; omega))
    rw [hcard] at he
    exact he
  have hpair := pair_sum ht hq hr hd hε hε' hcol
  unfold couponSum at hpair ⊢
  linarith only [log_le_sub_one_of_pos (div_pos hp h₀),hrow,hb,hs,hpair]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pair_sum
#print axioms PaperB.Overlap107.bound_from_single
