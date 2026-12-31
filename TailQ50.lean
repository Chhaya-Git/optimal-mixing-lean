module
public import PaletteQ50

@[expose] public section

/-! A uniform moment estimate for rows whose palette-hit probability is below the prescribed ceiling. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace TailQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open DrawO50 PaletteQ50

def rate (d q k : ℕ) (s b : ℝ) := (1-exp (-s))*mean d q b - s*k

variable {w : C → ℝ}

theorem laplace (h : Law w) (hq : 1 < B.card) (hb : hit B w ≤ b) (hs : 0 ≤ s) :
    E w (fun r : I → C => exp (-s*(vacant B r).card)) ≤
      exp (-(1-exp (-s))*mean (Fintype.card I) B.card b) := by
  have he := LaplaceO50.bound (I:=I) h hs B
  unfold E at *
  simp only [PaletteQ50.test] at he
  exact he.trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (lower h hq hb _)
    (neg_nonpos.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hs))))))

theorem exponential (h : Law w) (hq : 1 < B.card) (hb : hit B w ≤ b) (hs : 0 ≤ s) (k : ℕ) :
    E w (fun r : I → C => exp (rate (Fintype.card I) B.card k s b * ind (short B k r))) ≤
      2 := by
  let a := rate (Fintype.card I) B.card k s b
  have he (r : I → C) :
      exp (a*ind (short B k r)) ≤ 1 + exp (a+s*k)*exp (-s*(vacant B r).card) := by
    by_cases hr : short B k r
    · rw [ind_pos hr,mul_one,← exp_add]
      exact le_add_of_nonneg_of_le zero_le_one (exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (show (vacant B r).card ≤ k from hr) : ((vacant B r).card:ℝ) ≤ k) hs]))
    rw [ind_neg hr,mul_zero,exp_zero]
    exact le_add_of_nonneg_right (by positivity)
  refine le_trans (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (he r) (positive h r)) ?_
  simp only [mul_add,sum_add_distrib]
  have ht := DrawO50.total h I
  unfold E at ht
  rw [ht]
  simp_rw [mul_left_comm (DrawO50.weight w _) (exp (a+s*k)),← mul_sum]
  have hu := mul_le_mul_of_nonneg_left (laplace (I:=I) h hq hb hs) (exp_pos (a+s*k)).le
  rw [← exp_add,show a+s*k + -(1-exp (-s))*mean (Fintype.card I) B.card b=0 by
    unfold a rate; ring,exp_zero] at hu
  exact (add_le_add_right hu 1).trans_eq (by norm_num)

theorem masked (h : Law w) (hq : 1 < B.card) (hs : 0 ≤ s) (k : ℕ) :
    E w (fun r : I → C => exp (rate (Fintype.card I) B.card k s b *
      ind (hit B w ≤ b ∧ short B k r))) ≤ 2 := by
  by_cases hb : hit B w ≤ b
  · simpa only [hb,true_and] using exponential (I:=I) h hq hb hs k
  simp only [hb,false_and,ind_neg (not_false : ¬False),mul_zero,exp_zero,DrawO50.total h]
  norm_num

end TailQ50
#print axioms TailQ50.exponential
