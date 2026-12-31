module
public import Row117

@[expose] public section

/-! Subtract a fixed multiple of the row average. The constant part of
each row is divided by d, and the orthogonal part is unchanged. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {C : Type} [Fintype C]

def inner117 (N : C → Finset C) (x y : C → C → ℝ) :=
  ∑ i, ∑ j ∈ N i, x i j * y i j

def constantSq117 (N : C → Finset C) (D : ℝ) (x : C → C → ℝ) :=
  (∑ i, (rowMass117 N x i)^2) / D

def test117 (N : C → Finset C) (D d : ℝ) (x : C → C → ℝ) (i j : C) :=
  x i j - (1-1/d)*(rowMass117 N x i / D)

variable {N : C → Finset C} {D d : ℝ}

omit [Fintype C] in
theorem test_row117 (hcard : ∀ i, ((N i).card:ℝ) = D) (hD : 0 < D) (_hd : 1 ≤ d)
    (x : C → C → ℝ) (i : C) :
    rowMass117 N (test117 N D d x) i = rowMass117 N x i / d := by
  simp only [rowMass117,test117,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard]
  rw [mul_left_comm D, mul_div_cancel₀ _ hD.ne']
  ring

theorem test_inner117 (_hcard : ∀ i, ((N i).card:ℝ) = D) (_hD : 0 < D) (_hd : 1 ≤ d)
    (x : C → C → ℝ) :
    inner117 N (test117 N D d x) x =
      normSq117 N x - (1-1/d)*constantSq117 N D x := by
  rw [inner117,normSq117,constantSq117,sum_div,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [test117,sub_mul,sum_sub_distrib,←mul_sum,rowMass117,←sq]
  ring

theorem test_norm117 (hcard : ∀ i, ((N i).card:ℝ) = D) (hD : 0 < D) (hd : 1 ≤ d)
    (x : C → C → ℝ) :
    normSq117 N (test117 N D d x) =
      normSq117 N x - (1-1/d^2)*constantSq117 N D x := by
  rw [normSq117,normSq117,constantSq117,sum_div,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  let a := (1-1/d)*(rowMass117 N x i / D)
  have he (j : C) : (test117 N D d x i j)^2 = (x i j)^2 - 2*a*x i j + a^2 := by
    change (x i j-a)^2 = _
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hcard]
  unfold a rowMass117
  have hd' : 0 < d := zero_lt_one.trans_le hd
  field_simp
  ring

theorem test_constant117 (hcard : ∀ i, ((N i).card:ℝ) = D) (hD : 0 < D) (hd : 1 ≤ d)
    (x : C → C → ℝ) :
    constantSq117 N D (test117 N D d x) = constantSq117 N D x / d^2 := by
  simp only [constantSq117,test_row117 hcard hD hd,div_pow,←sum_div]
  ring

theorem test_zero117 (hcard : ∀ i, ((N i).card:ℝ) = D) (hD : 0 < D) (hd : 1 ≤ d)
    (x : C → C → ℝ) (hx : (∑ i, ∑ j ∈ N i, x i j) = 0) :
    (∑ i, ∑ j ∈ N i, test117 N D d x i j) = 0 := by
  change (∑ i, rowMass117 N (test117 N D d x) i) = 0
  simp only [test_row117 hcard hD hd,←sum_div]
  simp only [rowMass117,hx,zero_div]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.test_row117
#print axioms PaperB.Overlap107.test_inner117
#print axioms PaperB.Overlap107.test_norm117
#print axioms PaperB.Overlap107.test_constant117
#print axioms PaperB.Overlap107.test_zero117
