module
public import Tilt133

@[expose] public section

/-! On the fundamental interval [-π/2,3π/2], chord distance controls
distance to the two specified representatives of the Fourier peaks. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

theorem chord133 {x : ℝ} (hx : |x| ≤ 3*π/2) :
    |x| ≤ 6 * ‖Complex.exp (x * Complex.I) - 1‖ := by
  have h := abs_le.mp hx
  by_cases h₁ : π < x
  · have ht : |x-2*π| ≤ π := abs_le.mpr ⟨by linarith,by linarith⟩
    have hh := chord119 ht
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,div_one] at hh
    rw [abs_of_pos (pi_pos.trans h₁)]
    linarith only [hh,h.2,neg_le_abs (x-2*π)]
  by_cases h₂ : x < -π
  · have ht : |x+2*π| ≤ π := abs_le.mpr ⟨by linarith,by linarith⟩
    have hh := chord119 ht
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I,mul_one] at hh
    rw [abs_of_neg (h₂.trans (neg_neg_of_pos pi_pos))]
    linarith only [hh,h.1,le_abs_self (x+2*π)]
  have hh := chord119 (abs_le.mpr ⟨le_of_not_gt h₂,le_of_not_gt h₁⟩)
  linarith only [hh,abs_nonneg x]

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C} {μ : marked118 C d → ℝ}

theorem away133 (h : peaks118 N μ) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ u : reps118 N → ℝ,
      (∀ b, u b ∈ Set.Icc (-(Real.pi/2)) (3*Real.pi/2)) →
      r ≤ ‖u‖ → r ≤ ‖u - fun _ => Real.pi‖ →
      ‖series118 N μ (fun e => Complex.exp (u e * Complex.I))‖ ≤ ρ := by
  obtain ⟨ρ,hρ,hl,ht⟩ := away119 h (show 0 < r/6 by positivity)
  refine ⟨ρ,hρ,hl,?_⟩
  intro u hu h₁ h₂
  let z := fun e => Complex.exp (u e * Complex.I)
  refine ht z (fun _ => Complex.norm_exp_ofReal_mul_I _) ?_ ?_
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6),mul_comm]
    refine h₁.trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => ?_)
    have hb : |u b| ≤ 3*π/2 :=
      abs_le.mpr ⟨by linarith only [(hu b).1,pi_pos],(hu b).2⟩
    rw [Real.norm_eq_abs]
    exact (chord133 hb).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (z-1) b)
      (by norm_num))
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 6),mul_comm]
  refine h₂.trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => ?_)
  have hb : |u b-π| ≤ 3*π/2 :=
    abs_le.mpr ⟨by linarith only [(hu b).1],by linarith only [(hu b).2,pi_pos]⟩
  have hc := chord133 hb
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub_pi_mul_I,show -z b - 1 = -(z b+1) by ring,
    norm_neg] at hc
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact hc.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (z+1) b) (by norm_num))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.chord133
#print axioms PaperB.Overlap107.away133
