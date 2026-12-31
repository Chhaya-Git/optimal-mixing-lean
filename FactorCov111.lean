module
public import Factor111
public import Support111

@[expose] public section

/-! The initial mixed-event contraction is the covariance of the two
single-line probabilities. The estimates after centering use only
the original table, with no division by a coverage probability. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q : ℕ} {t : Cell q → ℝ}

def firstLine111 (d : ℕ) (i : Fin q) (p : Fin q → ℝ) (j : Fin q) :=
  chance (d:=d) (lineBoth111 i j) p

def avg111 (p f : Fin q → ℝ) := ∑ j, p j * f j

def cov111 (t : Cell q → ℝ) (f g : Fin q → ℝ) :=
  (∑ b : Cell q, t b * (f b.1 * g b.2)) - avg111 (lineRow t) f * avg111 (lineCol t) g

theorem change_cov111 (t : Cell q → ℝ) (f g : Fin q → ℝ) :
    (∑ b : Cell q, change111 t b * (f b.1 * g b.2)) = cov111 t f g := by
  simp only [change111,sub_mul,sum_sub_distrib,cov111]
  congr 1
  rw [Fintype.sum_prod_type,avg111,avg111,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [product111]
  ring

theorem both_cov111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ) :
    (∑ b, change111 t b * chance (d:=d) (both111 a b) (product111 t)) =
      cov111 t (firstLine111 d a.1 (lineRow t)) (firstLine111 d a.2 (lineCol t)) := by
  simp_rw [both_factor111]
  exact change_cov111 t (firstLine111 d a.1 (lineRow t)) (firstLine111 d a.2 (lineCol t))

theorem row_avg111 (t : Cell q → ℝ) (f : Fin q → ℝ) :
    (∑ b, t b * f b.1) = avg111 (lineRow t) f := by
  rw [Fintype.sum_prod_type,avg111]
  simp only [lineRow,sum_mul]

theorem col_avg111 (t : Cell q → ℝ) (g : Fin q → ℝ) :
    (∑ b, t b * g b.2) = avg111 (lineCol t) g := by
  rw [Fintype.sum_prod_type,sum_comm,avg111]
  simp only [lineCol,sum_mul]

theorem cov_centre111 (ht : Law t) (f g : Fin q → ℝ) :
    cov111 t f g = ∑ b, t b * ((f b.1 - avg111 (lineRow t) f) *
      (g b.2 - avg111 (lineCol t) g)) := by
  let v := avg111 (lineRow t) f
  let w := avg111 (lineCol t) g
  have he (b : Cell q) :
      t b * ((f b.1-v)*(g b.2-w)) =
        t b * (f b.1*g b.2) - t b*f b.1*w - t b*g b.2*v + t b*(v*w) := by ring
  change _ = ∑ b, t b * ((f b.1-v)*(g b.2-w))
  simp only [he,sum_add_distrib,sum_sub_distrib,←sum_mul,row_avg111,col_avg111,ht.total]
  change _ = (∑ b, t b*(f b.1*g b.2)) - v*w - w*v + 1*(v*w)
  unfold cov111 v w
  ring

theorem cov_translate111 (ht : Law t) (f g : Fin q → ℝ) (v w : ℝ) :
    cov111 t f g = cov111 t (fun i => f i - v) (fun j => g j - w) := by
  have hrow : avg111 (lineRow t) (fun i => f i-v) = avg111 (lineRow t) f - v := by
    simp only [avg111,mul_sub,sum_sub_distrib,←sum_mul,(lineRow_law ht).total,one_mul]
  have hcol : avg111 (lineCol t) (fun j => g j-w) = avg111 (lineCol t) g - w := by
    simp only [avg111,mul_sub,sum_sub_distrib,←sum_mul,(col_law111 ht).total,one_mul]
  rw [cov_centre111 ht,cov_centre111 ht _ _,hrow,hcol]
  simp only [sub_sub_sub_cancel_right]

theorem cov_delta111 (ht : Law t) (f g : Fin q → ℝ) (v w : ℝ) :
    (cov111 t f g)^2 ≤ deltaSq t *
      ((∑ i, (f i-v)^2) * ∑ j, (g j-w)^2) := by
  rw [cov_translate111 ht f g v w,←change_cov111]
  have hs : (∑ b : Cell q, ((f b.1-v)*(g b.2-w))^2) =
      (∑ i, (f i-v)^2)*(∑ j, (g j-w)^2) := by
    rw [Fintype.sum_prod_type,sum_mul]
    simp only [mul_pow,←mul_sum]
  rw [←hs]
  exact sum_mul_sq_le_sq_mul_sq univ (change111 t) (fun b => (f b.1-v)*(g b.2-w))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.change_cov111
#print axioms PaperB.Overlap107.both_cov111
#print axioms PaperB.Overlap107.row_avg111
#print axioms PaperB.Overlap107.col_avg111
#print axioms PaperB.Overlap107.cov_centre111
#print axioms PaperB.Overlap107.cov_translate111
#print axioms PaperB.Overlap107.cov_delta111
