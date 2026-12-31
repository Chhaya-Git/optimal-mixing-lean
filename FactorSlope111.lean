module
public import FactorCov111
public import Centre111
public import Budget111

@[expose] public section

/-! The initial logarithmic slope reduces to the covariance of two
one-dimensional ratios. Only upper bounds on their weighted squared
errors about arbitrary constants are needed. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q : ℕ} {t : Cell q → ℝ} {a : Cell q}

/-- The probability that the proposed first letter completes coverage,
with the letter absent in the tail, divided by the full coverage probability. -/
def firstRatio111 (d : ℕ) (i : Fin q) (p : Fin q → ℝ) (j : Fin q) :=
  firstLine111 d i p j / chance (d:=d+1) (lineValid111 i) p

theorem initial_cov111 (d : ℕ) (ht : Law t) (hs : ∀ b, 0 < t b → compat a b) :
    logSlope111 (d+1) a t 0 =
      ((d:ℝ)+1)*cov111 t (firstRatio111 d a.1 (lineRow t))
        (firstRatio111 d a.2 (lineCol t)) := by
  rw [logSlope111,mixed_mark111 ht hs,mix111_zero,valid_factor111,
    ←change_cov111,mul_div_assoc,sum_div]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [both_factor111,mul_div_assoc,firstRatio111,firstRatio111,div_mul_div_comm]
  rfl

def err111 (p f : Fin q → ℝ) (v : ℝ) := ∑ j, p j * (f j-v)^2

theorem err_min111 {p : Fin q → ℝ} (hp : Law p) (f : Fin q → ℝ) (v : ℝ) :
    err111 p f (avg111 p f) ≤ err111 p f v := by
  have he (w : ℝ) : err111 p f w = (∑ j, p j * (f j)^2) - 2*avg111 p f*w + w^2 := by
    have h (j : Fin q) : p j * (f j-w)^2 =
        p j * (f j)^2 - 2*(p j*f j)*w + p j*w^2 := by ring
    simp only [err111,h,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,hp.total,
      one_mul,avg111]
  rw [he,he]
  linarith only [sq_nonneg (avg111 p f-v)]

theorem abs_cov111 (ht : Law t) (f g : Fin q → ℝ) (v w : ℝ) :
    2*|cov111 t f g| ≤ err111 (lineRow t) f v + err111 (lineCol t) g w := by
  let F (i) := f i - avg111 (lineRow t) f
  let G (j) := g j - avg111 (lineCol t) g
  refine le_trans ?_ (add_le_add (err_min111 (lineRow_law ht) f v)
    (err_min111 (col_law111 ht) g w))
  rw [cov_centre111 ht]
  change 2 * |∑ b, t b * (F b.1 * G b.2)| ≤
    avg111 (lineRow t) (fun i => F i^2) + avg111 (lineCol t) (fun j => G j^2)
  rw [←row_avg111,←col_avg111,←sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [abs_mul,abs_of_nonneg (ht.nn b),mul_left_comm,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (ht.nn b)
  rcases le_total 0 (F b.1 * G b.2) with h|h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (F b.1 - G b.2)]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (F b.1 + G b.2)]

theorem abs_initial111 (d : ℕ) (ht : Law t) (hs : ∀ b, 0 < t b → compat a b)
    (v w : ℝ) :
    |logSlope111 (d+1) a t 0| ≤ ((d:ℝ)+1)/2 *
      (err111 (lineRow t) (firstRatio111 d a.1 (lineRow t)) v +
       err111 (lineCol t) (firstRatio111 d a.2 (lineCol t)) w) := by
  rw [initial_cov111 d ht hs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)+1)]
  linarith only [mul_le_mul_of_nonneg_left
    (abs_cov111 ht (firstRatio111 d a.1 (lineRow t)) (firstRatio111 d a.2 (lineCol t)) v w)
    (by positivity : 0 ≤ (d:ℝ)+1)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.initial_cov111
#print axioms PaperB.Overlap107.err_min111
#print axioms PaperB.Overlap107.abs_cov111
#print axioms PaperB.Overlap107.abs_initial111
