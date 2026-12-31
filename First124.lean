module
public import Clean124
public import Perm124
public import Valid124

@[expose] public section

/-! The first moment restricted to simple deals loses a factor depending only on the degree and palette size. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50
variable {V : Type} [Fintype V] {d q m : ℕ} {ε : ℝ}

variable [Nonempty V]

theorem clean_first124 (e : Deals V d m) (hq : 0 < q) (hm : Fintype.card V*d = 2*m)
    (hbig : 4*q*(2*(d+1)*d) ≤ Fintype.card V) (he : ε ≤ 1/(2*(q:ℝ))) :
    (∑ σ, balancedCount118 e σ q ε) * simpleCost124 d q ≤
      ∑ σ, cleanCount124 e σ q ε := by
  simp only [clean_sum124,balancedCount118,←sum_boole]
  rw [sum_comm, sum_comm (s:=univ) (t:=univ)
    (f:=fun (σ : Equiv.Perm (V × Fin d)) (c : V → Fin q) =>
      if decorate115 e σ c ∈ singleSet115 V d q (balancedOne118 d q ε) ∧
        Simple (source (e.trans σ)) univ then (1:ℝ) else 0),sum_mul]
  refine sum_le_sum fun c _ => ?_
  by_cases hc : ∀ b, |emp115 c b - 1/(q:ℝ)| < ε
  · simpa only [member124,hc,implies_true,and_true] using perm124 e hq hm hbig (large_of124 hq he hc)
  simp only [member124,hc,and_false,false_and,ite_false,sum_const_zero,zero_mul,le_refl]

theorem clean_lower124 (e : Deals V d m) (hq : 0 < q) (hm : Fintype.card V*d = 2*m)
    (hbig : 4*q*(2*(d+1)*d) ≤ Fintype.card V) (he : ε ≤ 1/(2*(q:ℝ))) (r : ℝ) :
    exp (-r) * moment118 e q ε 1 * simpleCost124 d q ≤
      (∑ σ, exp (-r) * cleanCount124 e σ q ε) /
        Fintype.card (Equiv.Perm (V × Fin d)) := by
  simp only [moment118,pow_one,←mul_sum,←mul_div_assoc,div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (clean_first124 e hq hm hbig he) (exp_pos _).le) (by positivity)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.clean_first124
#print axioms PaperB.Overlap107.clean_lower124
