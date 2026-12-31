module
public import EqualDelete108
public import EqualRatio108

@[expose] public section

/-! Two missed columns and all rows hit. All constants are finite and
the bound requires neither a Poisson comparison nor a regularity
hypothesis on row weights. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {t : Cell q → ℝ} {r : ℝ} {i j k : Fin q}

theorem miss_power (hjk : j ≠ k) (hz : 0 ≤ survive t {j,k})
    (hj : r-1 ≤ (d:ℝ)*lineCol t j) (hk : r-1 ≤ (d:ℝ)*lineCol t k) :
    survive t {j,k} ^ d ≤ 9 * exp (-2*r) := by
  have he : survive t {j,k} ≤ exp (-(lineCol t j+lineCol t k)) := by
    rw [survive,sum_pair hjk]
    linarith only [add_one_le_exp (-(lineCol t j+lineCol t k))]
  refine (pow_le_pow_left₀ hz he d).trans ?_
  rw [←exp_nat_mul]
  refine le_trans (b:=exp (1+1 + -2*r)) (exp_le_exp.mpr (by linarith only [hj,hk])) ?_
  rw [exp_add,exp_add,←sq]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (exp_pos 1).le
      (show exp 1 ≤ 3 by linarith only [exp_one_lt_d9]) 2).trans_eq (by norm_num))
    (exp_pos _).le

theorem two_after_delete (ht : Law t) (hjk : j ≠ k)
    (hz : 1/2 ≤ survive t {j,k}) (d : ℕ) {R : Finset (Fin q)}
    (hR : R.Nonempty) (hj : j ∉ R) (hk : k ∉ R) :
    rowHit (deleted t {j,k}) d (insert j (insert k R)) ≤
      (4*coupon d t j)*(4*coupon d t k)*Draw84.p d R.card := by
  have hdel := deleted_law ht (show 0 < survive t {j,k} by linarith only [hz])
  have hp (l : Fin q) : 0 ≤ min 1 ((d:ℝ)*lineRow (deleted t {j,k}) l) :=
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) ((lineRow_law hdel).nn l))
  have h₁ := deleted_price ht hz d (show j ∈ ({j,k} : Finset _) by simp)
  have h₂ := deleted_price ht hz d (show k ∈ ({j,k} : Finset _) by simp)
  exact (rowHit_two hdel d hR hjk hj hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (hp k) ((hp j).trans h₁))
      (Draw84.p_nonneg (card_pos.mpr hR) d))

/-- The exact unnormalised bound, with an arbitrary set of additional rows. -/
theorem two_missed_rows (ht : Law t) (hjk : j ≠ k) (hz : 1/2 ≤ survive t {j,k})
    (hβj : r-1 ≤ (d:ℝ)*lineCol t j) (hβk : r-1 ≤ (d:ℝ)*lineCol t k)
    {R : Finset (Fin q)} (hR : R.Nonempty) (hj : j ∉ R) (hk : k ∉ R) :
    chance (d:=d) (fun z => rowEvent (insert j (insert k R)) 0 z ∧ missCols {j,k} z) t ≤
    144*exp (-2*r)*coupon d t j*coupon d t k*Draw84.p d R.card := by
  have hp : 0 < survive t {j,k} := by linarith only [hz]
  rw [chance_delete _ hp]
  refine (mul_le_mul (miss_power hjk hp.le hβj hβk) (two_after_delete ht hjk hz d hR hj hk)
    (rowHit_nonneg (deleted_law ht hp) _ _) (by positivity)).trans_eq ?_
  ring

theorem coupon_nonneg (ht : Law t) (d : ℕ) (i : Fin q) : 0 ≤ coupon d t i := by
  have hrow : 0 ≤ offRow t i := sub_nonneg.mpr
    (single_le_sum (f:=fun j => t (i,j)) (fun j _ => ht.nn _) (mem_univ i))
  exact sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg _)) hrow))

/-- Equation (two) in the missing-column argument, with C = 288. -/
theorem two_missed (ht : Law t) (hq : 4 ≤ q) (hd : 300*q ≤ d)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hz : 1/2 ≤ survive t {j,k})
    (hβj : r-1 ≤ (d:ℝ)*lineCol t j) (hβk : r-1 ≤ (d:ℝ)*lineCol t k) :
    chance (d:=d) (fun z => rowEvent (univ.erase i) 0 z ∧ missCols {j,k} z) t /
      Draw84.p d (q-1) ≤ 288*exp (-2*r)*coupon d t j*coupon d t k := by
  let R := ((univ.erase i).erase k).erase j
  have hR : R.card = q-3 := by
    unfold R
    rw [card_erase_of_mem (by simp [hjk,Ne.symm hij]),card_erase_of_mem (by simp [Ne.symm hik]),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  have hi : insert j (insert k R) = univ.erase i := by
    ext m
    simp only [R,mem_insert,mem_erase,mem_univ]
    grind
  have he := two_missed_rows ht hjk hz hβj hβk
    (show R.Nonempty from card_pos.mp (by rw [hR];omega))
    (by simp [R]) (by simp [R])
  rw [hi,hR] at he
  have hp : 0 < Draw84.p d (q-1) := Draw84.p_pos (by omega) (by omega)
  apply (div_le_iff₀ hp).mpr
  refine he.trans ?_
  refine (mul_le_mul_of_nonneg_left (p_delete_two hq hd)
    (mul_nonneg (mul_nonneg (by positivity) (coupon_nonneg ht d j))
      (coupon_nonneg ht d k))).trans_eq ?_
  ring

/-- Direct check of the mass assumptions for two good column marginals. -/
theorem two_missed_scaled (ht : Law t) (hq : 8 ≤ q)
    (hr : 300 ≤ r) (hd : (d:ℝ) = r*q) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {ε : ℝ} (hε : ε ≤ 1) (hε' : r*ε ≤ 1)
    (hj : |(q:ℝ)*lineCol t j - 1| ≤ ε) (hk : |(q:ℝ)*lineCol t k - 1| ≤ ε) :
    chance (d:=d) (fun z => rowEvent (univ.erase i) 0 z ∧ missCols {j,k} z) t /
      Draw84.p d (q-1) ≤ 288*exp (-2*r)*coupon d t j*coupon d t k := by
  have hq' : (8:ℝ) ≤ q := by exact_mod_cast hq
  have hr' : 0 ≤ r := by linarith
  have h₀ : 300*q ≤ d := by
    have hu : 300*(q:ℝ) ≤ d := by rw [hd]; exact mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
    exact_mod_cast hu
  apply two_missed ht (by omega) h₀ hij hik hjk
  · rw [survive,sum_pair hjk]
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by linarith)
    linarith only [hε,hq',(abs_le.mp hj).2,(abs_le.mp hk).2]
  · rw [hd]
    linarith only [hε',mul_le_mul_of_nonneg_left (abs_le.mp hj).1 hr']
  · rw [hd]
    linarith only [hε',mul_le_mul_of_nonneg_left (abs_le.mp hk).1 hr']

end PaperB.Overlap107
#print axioms PaperB.Overlap107.miss_power
#print axioms PaperB.Overlap107.two_after_delete
#print axioms PaperB.Overlap107.two_missed_rows
#print axioms PaperB.Overlap107.coupon_nonneg
#print axioms PaperB.Overlap107.two_missed
#print axioms PaperB.Overlap107.two_missed_scaled
