module
public import InsideI50

@[expose] public section

/-! A binomial estimate by the generating function of all subsets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace BinomialI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

variable {I : Type*} {r : ℝ} {k : ℕ}

lemma weight (A : Finset I) (k : ℕ) (hr : 0 ≤ r) :
    ((A.card.choose k):ℝ)*r^k ≤ exp (A.card*r) := by
  calc
    _ = ∑ B ∈ A.powersetCard k, r^B.card := by
      have he : ∀ B ∈ A.powersetCard k, r^B.card = r^k :=
        fun B hB => by rw [(mem_powersetCard.mp hB).2]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard]
    _ ≤ ∑ B ∈ A.powerset, r^B.card :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
        (fun _ _ _ => by positivity)
    _ = (r+1)^A.card := by simpa using sum_pow_mul_eq_add_pow r 1 A
    _ ≤ _ := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (add_one_le_exp r) _

theorem choose (A : Finset I) (hr : 0 < r) (h : A.card ≤ (k:ℝ)*r) :
    (A.card.choose k:ℝ) ≤ (exp 1*r)^k := by
  have ht := weight A k (inv_nonneg.mpr hr.le)
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < r^k)] at ht
  rw [mul_pow,← exp_nat_mul,mul_one]
  refine ht.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  rwa [← div_eq_mul_inv,div_le_iff₀ hr]

end BinomialI50
#print axioms BinomialI50.choose
