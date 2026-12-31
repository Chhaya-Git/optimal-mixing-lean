module
public import Average109

@[expose] public section

/-! Keep 999/1000 of the source mass to retain the full 99/100
coefficient after averaging and the two-column correction. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

theorem Scale.source109 (H : Scale d q ℓ r) :
    0 < sourceTheta q ∧ sourceTheta q ≤ 1 ∧
      201000*(q:ℝ)^(9/10:ℝ) ≤ (sourceTheta q)^2*q := by
  have hp := H.qp
  have hq : 1 ≤ (q:ℝ) := by linarith only [H.many]
  unfold sourceTheta
  refine ⟨by positivity,rpow_le_one_of_one_le_of_nonpos hq (by norm_num),?_⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) hp.ne',log_pow,log_rpow hp,log_rpow hp]
  push_cast
  linarith only [H.loglo,H.big,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 201000)]


theorem Profile.heavy109 (D : Profile x P) (H : Scale d q ℓ r) (hx : MassBound x)
    (hh : hbar x P ≤ 100*(defects x + 1)/(q:ℝ)^2) :
    999/1000 ≤ ∑ a ∈ sources108 x P, cell x a := by
  obtain ⟨ht,_,hcost⟩ := H.source109
  have hp := H.qp
  have h₁ : 1 ≤ (q:ℝ)^(9/10:ℝ) :=
    Real.one_le_rpow (by linarith only [H.many]) (by norm_num)
  have h₂ := (le_div_iff₀ (by positivity)).mp hh
  have h₃ := source_loss (P:=P) D.bal H
  apply le_of_mul_le_mul_left _ (show 0 < (sourceTheta q)^2*(q:ℝ) by positivity)
  unfold MassBound at hx
  linarith only [h₁,h₂,h₃,hcost,hx]


theorem Scale.omit109 (H : Scale d q ℓ r) :
    exp (-r) ≤ 1/80 ∧ (1+r)/(q:ℝ) ≤ 1/100 := by
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have h := (square_budget H.many H.big H.loglo H.upper).1
  have h₀ : √q ≤ (q:ℝ) := (Real.sqrt_le_iff).mpr
    ⟨H.qp.le,by nlinarith only [H.many]⟩
  have hp := H.qp
  exact ⟨(mul_le_mul_iff_right₀ hp).mp (by linarith only [H.upper,h,h₀,hℓ]),
    (div_le_iff₀ hp).mpr (by linarith only [h,h₀,H.high,H.lp])⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.heavy109
#print axioms PaperB.Overlap107.Scale.omit109

