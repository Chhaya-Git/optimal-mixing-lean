module
public import Main130
public import Compatible130

@[expose] public section

/-! The target disjoint count is the ordinary limit times a product of cyclic transition traces. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {k : ℕ}

def trace_product131 (d q : ℕ) (r : Fin k → ℕ) :=
  ∏ i : Fin k, ((trans116 q (theta116 d (q-1)) ^ (i.val+1)).trace)^(r i)

theorem target131 (d q : ℕ) (r : Fin k → ℕ) :
    (∏ i : Fin k, (plantedMeans126 d q i.val)^(r i)) * mult129 r =
      ((d:ℝ)-1)^(Fintype.card (pos129 (lengths129 r))) * trace_product131 d q r := by
  have hf := (div_eq_iff (mult_pos129 r).ne').mp (factor129 d r)
  have he (x : ℝ) : 1 + (x - 1) = x := by ring
  simp only [plantedMeans126,meanShift126,biases125,delta116,
    he,
    mul_pow,prod_mul_distrib]
  rw [hf,mul_right_comm]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.target131
