module
public import UpperX50
public import SpectrumBX50

@[expose] public section

namespace PaperB.Redraw93
open Real EnsembleY50

/-- Removing the spectral hypothesis from the upper cut estimate costs
at most another eight times d³/n in probability. -/
theorem upper93 {V : Type*} [Fintype V] {d : ℕ}
    (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ)) (hm : Even (Fintype.card V*d))
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V) :
    uniform d (fun G : Network V => ¬ UpperX50.Upper G (log d) 1024) ≤
      11*(d:ℝ)^3/Fintype.card V := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := zero_lt_one.trans hd'
  have hl' : 1 ≤ log (d:ℝ) := by linarith only [hl]
  have he := exp_log hd₀
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) hl').trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hl,he,(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩
  have hu := UpperX50.probability H
  rw [he] at hu
  have ht : exp (-(Fintype.card V * log (d:ℝ)/(d:ℝ)^3)) ≤
      (d:ℝ)^3/Fintype.card V := by
    rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) H.hn, one_mul]
    apply (div_le_iff₀' (pow_pos hd₀ 3)).mp
    apply le_trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right H.hn.le hl') (pow_pos hd₀ 3).le)
    linarith only [add_one_le_exp (Fintype.card V * log (d:ℝ)/(d:ℝ)^3)]
  refine le_trans (UnionH50.two d ?_) ((add_le_add (SpectrumBX50.direct he hl hs hm) hu).trans ?_)
  · intro G h
    exact or_iff_not_imp_left.mpr fun hg => ⟨not_not.mp hg,h⟩
  · rw [mul_div_assoc, mul_div_assoc, mul_div_assoc 11]
    linarith only [ht]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.upper93
