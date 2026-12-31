module
public import Main91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Real EnsembleY50 Finset PaperB.Draw84
variable {V : Type*} [Fintype V] [Nonempty V]
    {d M Q : ℕ} {ℓ C₀ B : ℝ}

theorem BandData.regular_failure (a : BandData V d M Q ℓ C₀ B) :
    uniform d (fun G : Network V => Centred45.residual G d ∧ ¬countA d (Q+1) ℓ C₀ B G) ≤
      2*(d:ℝ)^2/Fintype.card V := by
  let bad (m : ℕ) (G : Network V) := Centred45.residual G d ∧
    ¬countProperty d Q m ℓ C₀ B (none : Option (Fin (m+1))) G
  have hw (G : Network V) (h : Centred45.residual G d ∧ ¬countA d (Q+1) ℓ C₀ B G) :
      ∃ m ∈ Icc 1 Q, bad m G := by
    have hQ : 32 ≤ Q := by exact_mod_cast a.ratios.1
    have hg : ¬allPalettes d Q ℓ C₀ B G := fun h' => h.2 (all_to_count hQ G h')
    unfold allPalettes at hg
    push Not at hg
    obtain ⟨m,hm,h'⟩ := hg
    exact ⟨m,hm,h.1,h'⟩
  refine (UnionH50.union d (Icc 1 Q) bad hw).trans ?_
  have hc : (Icc 1 Q).card = Q := by rw [Nat.card_Icc]; omega
  have hu : ∀ m ∈ Icc 1 Q, uniform d (bad m) ≤ exp (-(Fintype.card V:ℝ)/(2*((Q:ℝ)+1))) := by
    intro m hm
    exact a.single_palette (none : Option (Fin (m+1))) (by simp)
      (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul,hc]
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd := a.ratios.2.1
  have he : exp (-(Fintype.card V:ℝ)/(2*((Q:ℝ)+1))) ≤
      2*((Q:ℝ)+1)/Fintype.card V := by
    rw [neg_div,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) hn]
    have hl := add_one_le_exp ((Fintype.card V:ℝ)/(2*((Q:ℝ)+1)))
    have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*((Q:ℝ)+1) by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity)] at ht
    linarith
  apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Q)).trans
  have hm := mul_le_mul (show (Q:ℝ) ≤ d by linarith) hd (by positivity) (Nat.cast_nonneg d)
  field_simp
  linarith only [hm]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.BandData.regular_failure
