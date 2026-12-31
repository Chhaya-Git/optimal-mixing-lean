module
public import Main92

@[expose] public section

namespace PaperB.Tables92
open Real Finset EnsembleY50

/-- Simultaneous bound over all palettes up to the degree. -/
theorem union93 {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (hd : 1 ≤ (d:ℝ)) (hl : 1 ≤ log (d:ℝ)) (P : ℕ → Network V → Prop)
    (h : ∀ q ∈ Finset.Icc 1 d, EnsembleY50.uniform d (P q) ≤
      (q:ℝ)*exp (-(Fintype.card V:ℝ)*log d)) :
    EnsembleY50.uniform d (fun G : Network V => ∃ q ∈ Finset.Icc 1 d, P q G) ≤
      (d:ℝ)^3/Fintype.card V := by
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have he : (Fintype.card V:ℝ) ≤ exp ((Fintype.card V:ℝ)*log d) := by
    linarith only [mul_le_mul_of_nonneg_left hl hn.le,
      add_one_le_exp ((Fintype.card V:ℝ)*log d)]
  have ht : exp (-(Fintype.card V:ℝ)*log d) ≤ (Fintype.card V:ℝ)⁻¹ := by
    rw [neg_mul,exp_neg]
    exact inv_anti₀ hn he
  refine (UnionH50.union d (Icc 1 d) P (fun _ hv => hv)).trans ?_
  have hb (q : ℕ) (hq : q ∈ Icc 1 d) :
      uniform d (P q) ≤ (d:ℝ)*(Fintype.card V:ℝ)⁻¹ :=
    (h q hq).trans (mul_le_mul (Nat.cast_le.mpr (mem_Icc.mp hq).2) ht
      (exp_pos _).le (Nat.cast_nonneg _))
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, ← sq,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hd (by decide : 2 ≤ 3)) hn.le

end PaperB.Tables92
#print axioms PaperB.Tables92.union93
