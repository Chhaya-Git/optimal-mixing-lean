module
public import Dyadic97

@[expose] public section

namespace PaperB.Redraw93
open Real

/-- All dyadic thresholds are below the initial short-list cutoff. -/
theorem Ladder96.level_le97 {ℓ B D : ℝ} (P : Ladder96 ℓ B) (hl : 0 < ℓ)
    (hv : P.v = D/ℓ) (hd : 1/c₃ choiceB ≤ D) (j : ℕ) :
    P.level j ≤ c₃ choiceB*ℓ := by
  have hc := short_constant choice.1
  have hD := lt_of_lt_of_le (one_div_pos.mpr hc) hd
  have h' : 1 ≤ c₃ choiceB * D := (div_le_iff₀' hc).mp hd
  unfold level
  rw [hv]
  calc
    _ ≤ 1/(D/ℓ) := one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    _ = (1/D)*ℓ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mpr h') hl.le

/-- Choose the reciprocal scale once, before choosing the degree. The
final linear cutoff is consequently uniform in the degree as well. -/
theorem constants97 (C₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℝ, ∀ ℓ : ℝ, L ≤ ℓ →
      10^36 ≤ ℓ ∧ 10^10*(1+2*choiceB) ≤ log ℓ ∧ 4*C₀ ≤ log ℓ ∧
      4 ≤ c₃ choiceB*ℓ ∧ ∃ D : ℝ, 1 ≤ D ∧
        exp (2*((2+4*C₀)+(3+4/c₃ choiceB)+10)) ≤ D ∧
        log (32*D) ≤ ℓ/100 ∧ 1/c₃ choiceB ≤ D ∧
        ∃ P : Ladder96 ℓ (2+4*C₀), P.last = c*ℓ ∧ P.v = D/ℓ ∧
          (∀ j ≤ P.N, 1/((2:ℝ)^j)^50 ≤ P.a j) ∧ (2:ℝ)^P.N ≤ ℓ := by
  let D := max 1 (max (exp (2*((2+4*C₀)+(3+4/c₃ choiceB)+10))) (1/c₃ choiceB))
  have hD : 1 ≤ D := le_max_left _ _
  have he := (le_max_right 1 (max (exp (2*((2+4*C₀)+(3+4/c₃ choiceB)+10))) (1/c₃ choiceB)))
  obtain ⟨he₁,he₂⟩ := max_le_iff.mp he
  obtain ⟨c,hc,L,hL⟩ := dyadic97 (2+4*C₀) D hD
  let R := max (10^10*(1+2*choiceB)) (4*C₀)
  let L' := max L (max (10^36) (max (exp R) (max (4/c₃ choiceB) (100*log (32*D)))))
  refine ⟨c,hc,L',?_⟩
  intro ℓ h
  simp only [L', max_le_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hlog := log_le_log (exp_pos _) h₃
  simp only [log_exp, R, max_le_iff] at hlog
  exact ⟨h₂,hlog.1,hlog.2,(div_le_iff₀' (short_constant choice.1)).mp h₄,
    D,hD,he₁,by linarith only [h₅],he₂,hL ℓ h₁⟩

end PaperB.Redraw93

#print axioms PaperB.Redraw93.Ladder96.level_le97
#print axioms PaperB.Redraw93.constants97
