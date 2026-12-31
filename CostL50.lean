module
public import PriceL50

@[expose] public section

/-! Collect the row, colouring, table and graph counts in one exponent. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 GraphY50 EdgesT50 PoolA50 MatrixA50 ProfileA50 CountA50
namespace CostL50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {D : Table C} {a b c u w : ℝ}
open ExponentL50 TailO50 DenominatorN50

def cost (n d q k : ℕ) (s p : ℝ) :=
  n*(log q + log 2 + 8 - (d:ℝ)/(2*q) - p*rate d q k s) +
    (q:ℝ)^2 * (1+2*log ((n:ℝ)*d+1))

variable {q : ℕ}

lemma expand (hq : 0 < q) (h : n*d = 2*m) :
    (q:ℝ)^n * OrdersBoundA50.factor n d q k p s (volume n d m*exp (extra q m)) =
    exp (cost n d q k s p) * volume n d m := by
  have he : (n:ℝ)*d = 2*(m:ℝ) := by exact_mod_cast h
  have h₀ : (q:ℝ)^n = exp (n*log q) := by
    rw [exp_nat_mul,exp_log (by positivity)]
  have h₁ : (2:ℝ)^n = exp (n*log 2) := by
    rw [exp_nat_mul,exp_log (by positivity)]
  have h₂ : ((n:ℝ)*d+1)^(q^2) = exp ((q:ℝ)^2*log ((n:ℝ)*d+1)) := by
    rw [← Nat.cast_pow,exp_nat_mul,exp_log (by positivity)]
  have h₃ : cost n d q k s p =
      n*log q + (q:ℝ)^2*log ((n:ℝ)*d+1) + extra q m + n*log 2 +
      -(rate d q k s*(p*n)) + 8*n := by
    rw [cost,extra,PairL50.budget,← he,show (m:ℝ) = n*(d:ℝ)/2 by linarith]
    ring
  rw [OrdersBoundA50.factor,WeightedA50.loss,h₀,h₁,h₂,h₃]
  simp only [exp_add]
  ring

end CostL50
#print axioms CostL50.expand
