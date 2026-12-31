module
public import Mix111

@[expose] public section

/-! The two coincidence factors give a symmetric matrix of row sums
at most four. This converts a pointwise two-letter estimate into a
quadratic bound without losing a factor of the palette size. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q : ℕ}

def pairWeight111 (b c : Cell q) :=
  (if b.1 = c.1 then (1:ℝ) else (q:ℝ)⁻¹) *
  (if b.2 = c.2 then (1:ℝ) else (q:ℝ)⁻¹)

theorem pairWeight_nn111 (b c : Cell q) : 0 ≤ pairWeight111 b c := by
  unfold pairWeight111
  exact mul_nonneg (ite_nonneg zero_le_one (by positivity))
    (ite_nonneg zero_le_one (by positivity))

theorem pairWeight_symm111 (b c : Cell q) : pairWeight111 b c = pairWeight111 c b := by
  simp only [pairWeight111,eq_comm]

private theorem single_weight_sum111 (i : Fin q) :
    (∑ j, if i = j then (1:ℝ) else (q:ℝ)⁻¹) ≤ 2 := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  calc
    _ ≤ ∑ j : Fin q, ((if i = j then (1:ℝ) else 0) + (q:ℝ)⁻¹) := by
      refine sum_le_sum fun j _ => ?_
      split
      · exact le_add_of_nonneg_right (by positivity)
      simp
    _ = 2 := by
      rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
      norm_num

theorem pairWeight_sum111 (b : Cell q) : ∑ c, pairWeight111 b c ≤ 4 := by
  rw [Fintype.sum_prod_type]
  have h := (mul_le_mul (single_weight_sum111 b.1) (single_weight_sum111 b.2)
    (sum_nonneg fun _ _ => ite_nonneg zero_le_one (by positivity)) (by norm_num)).trans_eq
    (show (2:ℝ)*2=4 by norm_num)
  rw [sum_mul] at h
  simp_rw [mul_sum] at h
  exact h

theorem pair_weight111 (t : Cell q → ℝ) :
    (∑ b, ∑ c, |change111 t b * change111 t c| * pairWeight111 b c) ≤ 4 * deltaSq t := by
  let F (b c : Cell q) := (change111 t b)^2 * pairWeight111 b c
  have h₁ : (∑ b, ∑ c, F b c) ≤ 4*deltaSq t := by
    unfold deltaSq
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    unfold F
    rw [←mul_sum,mul_comm 4]
    exact mul_le_mul_of_nonneg_left (pairWeight_sum111 b) (sq_nonneg _)
  have h₂ (b c : Cell q) :
      |change111 t b * change111 t c| * pairWeight111 b c ≤ (F b c + F c b)/2 := by
    have h : 2*|change111 t b * change111 t c| ≤ (change111 t b)^2 + (change111 t c)^2 := by
      rw [abs_mul]
      linarith only [sq_nonneg (|change111 t b|-|change111 t c|),
        sq_abs (change111 t b),sq_abs (change111 t c)]
    unfold F
    rw [pairWeight_symm111 c b]
    linarith only [mul_le_mul_of_nonneg_right h (pairWeight_nn111 b c)]
  refine (sum_le_sum fun b _ => sum_le_sum fun c _ => h₂ b c).trans ?_
  simp only [←sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun b c => F c b)]
  linarith only [h₁]

theorem pair_form111 (t : Cell q → ℝ) (M : Cell q → Cell q → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hM : ∀ b c, |M b c| ≤ K * pairWeight111 b c) :
    |∑ b, ∑ c, change111 t b * change111 t c * M b c| ≤ 4 * K * deltaSq t := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ K * ∑ b, ∑ c, |change111 t b * change111 t c| * pairWeight111 b c := by
      rw [mul_sum]
      refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun c _ => ?_
      rw [abs_mul,mul_left_comm K]
      exact mul_le_mul_of_nonneg_left (hM b c) (abs_nonneg _)
    _ ≤ K*(4*deltaSq t) := mul_le_mul_of_nonneg_left (pair_weight111 t) hK
    _ = _ := by ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pairWeight_sum111
#print axioms PaperB.Overlap107.pair_weight111
#print axioms PaperB.Overlap107.pair_form111
