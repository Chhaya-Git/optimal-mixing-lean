module
public import Geometry94
public import Retain94
public import Package93

@[expose] public section

namespace PaperB.Redraw93
open Real EnsembleY50 Tables92

/-- The two counting estimates, the set cut and the triangle budget
hold simultaneously on the original graph. -/
theorem inputs94 {V : Type*} [Fintype V] {d : ℕ} {C₀ B : ℝ}
    (hh : Even (Fintype.card V*d)) (hd : 1 < d)
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V)
    (hB : 1 < B) (hl : 10^10*(1+2*B) ≤ log (log d))
    (hc : 4*C₀ ≤ log (log d)) :
    uniform d (fun G : Network V =>
      ¬(countBoth d C₀ B G ∧ UpperX50.Upper G (log d) 1024 ∧
        (d:ℝ)*Rare44.mass (RegularB50.triangle G) ≤
          Fintype.card V/((d:ℝ)*(log d)^2))) ≤
      420000*(d:ℝ)^5*(log d)^2/Fintype.card V := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd.le
  have hp := log_pos (by exact_mod_cast hd : (1:ℝ) < d)
  have hl' : 10^36 ≤ log (d:ℝ) := by
    rw [← log_le_log_iff (by positivity) hp, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), hB, hl]
  refine (UnionH50.two d ?_).trans
    ((add_le_add (graph_inputs hh hd hn hB hl hc) (triangles94 hd hl' hn)).trans ?_)
  · intro G h
    exact not_and_or.mp (fun ⟨⟨h₁,h₂⟩,h₃⟩ => h ⟨h₁,h₂,h₃⟩)
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hpow : (d:ℝ)^3 ≤ (d:ℝ)^5*(log d)^2 :=
      (pow_le_pow_right₀ hd' (by decide : 3 ≤ 5)).trans
        (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (show 1 ≤ log (d:ℝ) by linarith only [hl'])))
    linarith only [hpow, pow_nonneg (Nat.cast_nonneg (α:=ℝ) d) 3]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.inputs94
