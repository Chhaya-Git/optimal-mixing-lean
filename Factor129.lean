module
public import Rows129

@[expose] public section

/-! Removing the choices of orientation and starting point gives the
product of powers of the ordinary cycle means. -/
noncomputable section
namespace PaperB.Overlap107
open Finset

def lengths129 {k : ℕ} (r : Fin k → ℕ) (b : Σ i : Fin k, Fin (r i)) := b.1.val

def mult129 {k : ℕ} (r : Fin k → ℕ) : ℝ :=
  ∏ i : Fin k, (2*((i.val+1:ℕ):ℝ))^(r i)

theorem mult_pos129 {k : ℕ} (r : Fin k → ℕ) : 0 < mult129 r :=
  prod_pos fun _ _ => by positivity

theorem factor129 (d : ℕ) {k : ℕ} (r : Fin k → ℕ) :
    ((d:ℝ)-1)^(Fintype.card (pos129 (lengths129 r))) / mult129 r =
      ∏ i : Fin k, (means125 d i.val)^(r i) := by
  have hc : Fintype.card (pos129 (lengths129 r)) = ∑ i : Fin k, (i.val+1)*r i := by
    unfold pos129
    rw [Fintype.card_sigma,Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = ∑ _b : Fin (r i), (i.val+1) := sum_congr rfl fun b _ => Fintype.card_fin _
      _ = _ := by simp [mul_comm]
  simp only [hc,means125,cycleMean116,div_pow,←pow_mul,prod_div_distrib,
    prod_pow_eq_pow_sum,mult129]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mult_pos129
#print axioms PaperB.Overlap107.factor129
