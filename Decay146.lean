module
public import Defs144

@[expose] public section

/-! The exponential saving from the failed steps covers the choice of
their positions, the simplicity conditioning, and a union over palettes. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset

theorem decay146 {d n r : ℕ} {ℓ p : ℝ}
    (hl : 1000 ≤ ℓ) (hr : (n:ℝ) ≤ r*exp (ℓ/4)) (hs : 100*(d:ℝ)^2 ≤ r)
    (hp : 0 ≤ p) (hu : p ≤ exp (-0.4*ℓ)) :
    exp (4*(d:ℝ)^2) * ((n.choose r:ℝ) * p^r) ≤ exp (-0.1*ℓ*r) := by
  have hc : (n.choose r:ℝ) ≤ (exp 1 * exp (ℓ/4)) ^ r := by
    have he := BinomialI50.choose (univ : Finset (Fin n)) (k:=r) (exp_pos (ℓ/4))
    simp only [card_univ,Fintype.card_fin] at he
    exact he hr
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hc (pow_le_pow_left₀ hp hu r) (pow_nonneg hp _) (by positivity))
    (exp_pos _).le).trans ?_
  rw [←mul_pow,←exp_add,←exp_add,←exp_nat_mul,←exp_add,exp_le_exp]
  linarith only [hs,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) r),
    Nat.cast_nonneg (α:=ℝ) r]

theorem palettes146 {d r : ℕ} {ℓ : ℝ} (hl : 1000 ≤ ℓ) (hd : (d:ℝ) = exp ℓ)
    (hr : 100 ≤ r) :
    (2*(d:ℝ)+1)*exp (-0.1*ℓ*r) ≤ exp (-0.05*ℓ*r) := by
  have h₀ : 3 ≤ (d:ℝ) := by linarith only [hd,hl,add_one_le_exp ℓ]
  have h₁ : 2*(d:ℝ)+1 ≤ exp (2*ℓ) := by
    rw [two_mul ℓ,exp_add,←hd]
    nlinarith only [h₀]
  refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  have h₂ : 100 ≤ (r:ℝ) := by exact_mod_cast hr
  linarith only [hl,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ℓ by linarith only [hl])]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.decay146
#print axioms PaperB.Overlap107.palettes146
