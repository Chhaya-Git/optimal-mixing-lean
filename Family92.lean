module
public import ConditionY50
public import UnionH50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Finset Real EnsembleY50

/-- Union over the colour assignment and two arbitrary sets, charging
the conditioning on regularity once for each fixed proposal. -/
theorem union_all {V α : Type*} [Fintype V] [Fintype α] {d : ℕ} {ℓ : ℝ}
    (hd : 16 ≤ d) (hn : d < Fintype.card V) (hm : Even (Fintype.card V*d))
    (hl : log (d:ℝ) = ℓ) (hc : (Fintype.card α : ℝ)*4 ≤ exp (2*ℓ))
    (P : Network V → Prop) (A : (V → α) → Finset V → Finset V → Network V → Prop)
    (cover : ∀ G, P G → ∃ c F Y, A c F Y G)
    (bound : ∀ c F Y, ExposeT50.prob ((d:ℝ)/Fintype.card V)
      (fun s => A c F Y (EdgesT50.graph s)) ≤ exp (-(6:ℝ)*Fintype.card V*ℓ)) :
    EnsembleY50.uniform d P ≤ exp (-(Fintype.card V:ℝ)*ℓ) := by
  let T := (V → α) × Finset V × Finset V
  let f := fun i : T => A i.1 i.2.1 i.2.2
  have hcount : (Fintype.card T : ℝ) ≤ exp (Fintype.card V * (2*ℓ)) := by
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num; exact hc) _
  have hsingle (i : T) : uniform d (f i) ≤ exp (-(3:ℝ)*Fintype.card V*ℓ) := by
    apply (ConditionY50.transfer hd hn hm (f i)).trans
    apply (mul_le_mul_of_nonneg_left (bound i.1 i.2.1 i.2.2) (exp_pos _).le).trans_eq
    rw [← exp_add, hl]
    congr 1
    ring
  refine (UnionH50.union d univ f ?_).trans ?_
  · intro G hG
    obtain ⟨c,F,Y,h⟩ := cover G hG
    exact ⟨(c,F,Y), mem_univ _, h⟩
  apply (sum_le_sum (fun i _ => hsingle i)).trans
  rw [sum_const, card_univ, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hcount (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

end PaperB.Tables92
#print axioms PaperB.Tables92.union_all
