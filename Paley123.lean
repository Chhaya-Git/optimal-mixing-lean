module
public import Main121

@[expose] public section

/-! A uniform lower probability from the first two normalized moments.
A pointwise square bounds the contribution above the threshold. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1700000

theorem finite_paley123 {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h₁ : a ≤ (∑ s, X s) / Fintype.card Ω)
    (h₂ : (∑ s, (X s)^2) / Fintype.card Ω ≤ b) :
    a^2/(4*b) ≤ (∑ s, if a/2 ≤ X s then (1:ℝ) else 0) / Fintype.card Ω := by
  have hn : 0 < (Fintype.card Ω:ℝ) := by positivity
  have h (s : Ω) : 4*a*b*X s ≤ 2*a^2*b + a^2*(X s)^2 +
      4*b^2*(if a/2 ≤ X s then (1:ℝ) else 0) := by
    split
    · linarith only [sq_nonneg (a*X s-2*b),mul_nonneg (sq_nonneg a) hb.le]
    · rename_i he
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge he)
        (show 0 ≤ a*b by positivity),mul_nonneg (sq_nonneg a) (sq_nonneg (X s))]
  have hs := sum_le_sum (s:=univ) fun s _ => h s
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ←mul_sum,←mul_sum] at hs
  rw [div_le_div_iff₀ (by positivity) hn]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hs,mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp h₁)
    (show 0 ≤ a*b by positivity),mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp h₂)
    (sq_nonneg a)]

theorem paley123 {V J : Type} [Fintype V] {d q : ℕ}
    (e : J × Bool ≃ V × Fin d) (ε r : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : a ≤ Real.exp (-r) * moment118 e q ε 1)
    (h₂ : Real.exp (-(2*r)) * moment118 e q ε 2 ≤ b) :
    a^2/(4*b) ≤ (∑ σ : Equiv.Perm (V × Fin d),
      if a/2 ≤ Real.exp (-r) * balancedCount118 e σ q ε then (1:ℝ) else 0) /
        Fintype.card (Equiv.Perm (V × Fin d)) := by
  refine finite_paley123 (fun σ => exp (-r) * balancedCount118 e σ q ε) ha hb ?_ ?_
  · rw [←mul_sum,mul_div_assoc]
    simpa only [moment118,pow_one] using h₁
  simp only [mul_pow,←mul_sum]
  rw [mul_div_assoc,sq (exp (-r)),←exp_add,show -r + -r = -(2*r) by ring]
  exact h₂

end PaperB.Overlap107
#print axioms PaperB.Overlap107.finite_paley123
#print axioms PaperB.Overlap107.paley123
