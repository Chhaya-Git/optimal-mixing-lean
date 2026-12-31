module
public import MassN50

@[expose] public section

/-! Adding an ordering of incident edges at every vertex pays for the degree-profile cost. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace StubsN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

lemma factorial (h : n*d = 2*m) :
    √d^n * exp (-(2*m)) * (d:ℝ)^(2*m) ≤ (d.factorial:ℝ)^n := by
  have hp : √d * ((d:ℝ)/exp 1)^d ≤ d.factorial := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Stirling.le_factorial_stirling d)
    exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Real.pi_gt_three]))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp n)
  rw [mul_pow,← pow_mul,mul_comm d n,h,div_pow,exp_neg,← exp_nat_mul]
  push_cast
  exact le_of_eq (by ring)

lemma simplify (hn : 0 < n) :
    ((d:ℝ)/n)^m * ((n:ℝ)*d)^m = (d:ℝ)^(2*m) := by
  rw [← mul_pow,pow_mul]
  congr 1
  field_simp

theorem bound (h : n*d = 2*m) (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (he : exp m ≤ c*(exp (4*n)*√d^n)*exp (4*n)*((d:ℝ)/n)^m) :
    exp (-(m:ℝ))*((n:ℝ)*d)^m ≤ c*(d.factorial:ℝ)^n*exp (8*n) := by
  have hv := mul_le_mul_of_nonneg_right he
    (show 0 ≤ exp (-(2*(m:ℝ)))*((n:ℝ)*d)^m by positivity)
  have hu : exp (-(m:ℝ)) = exp m * exp (-(2*m)) := by
    rw [← exp_add]
    exact congrArg exp (by ring)
  have ht : exp (8*(n:ℝ)) = exp (4*n)*exp (4*n) := by
    rw [← exp_add]
    exact congrArg exp (by ring)
  rw [hu,mul_assoc]
  refine hv.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factorial h) hc) (exp_pos _).le)
  rw [ht,← simplify hn]
  exact le_of_eq (by ring)

end StubsN50
#print axioms StubsN50.bound
