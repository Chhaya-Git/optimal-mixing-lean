module
public import Hit107

@[expose] public section

/-! The part of the covering estimate still needed for the rate
calculation. Z collects the two remaining marginal and correlation
errors on the sources where the small-distance estimate is used. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

def Keep (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ)
    (τ θ g : ℝ) (Z : Cell q → ℝ) :=
  ∀ a, 0 < cell x a → hsrc x P a < τ →
    ∃ D : Finset (Cell q),
      (∀ b ∈ D, GoodCell (tilted x P a) ((q:ℝ)^(-(1/8):ℝ)) b) ∧
      gain x P a ≤ (1+θ)*(∑ b ∈ D, keepExp d (tilted x P a) b) +
        g*((largeCells (tilted x P a)).card:ℝ) + Z a

def devPrice (q : ℕ) (r θ g : ℝ) :=
  exp (-r)*(θ+(1+θ)*108*r*(q:ℝ)^(-(1/8):ℝ)) + 3400*g

def hellPrice (q : ℕ) (r θ g : ℝ) :=
  (1+θ)*144*exp (-r)*(q:ℝ)^(5/4:ℝ) + 3400*g*q

def residual (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ)
    (τ : ℝ) (Z : Cell q → ℝ) :=
  ∑ a, cell x a * (if hsrc x P a < τ then Z a else 0)

variable {τ θ g B r e f : ℝ} {Z : Cell q → ℝ}

theorem Profile.average_gain (D : Profile x P)
    (h : ∀ a, 0 < cell x a → gain x P a ≤
      (exp (-r)*star x + devPrice q r θ g*dev x) +
        B*hsrc x P a + (if hsrc x P a < τ then Z a else 0)) :
    correction x P ≤ exp (-r)*star x + devPrice q r θ g*dev x +
      B*hbar x P + residual x P τ Z := by
  have hh (a : Cell q) : cell x a * gain x P a ≤
      (exp (-r)*star x + devPrice q r θ g*dev x) * cell x a +
        B*(cell x a * hsrc x P a) + cell x a * (if hsrc x P a < τ then Z a else 0) := by
    rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
    · simp [←ha]
    linarith only [mul_le_mul_of_nonneg_left (h a ha) ha.le]
  have ht := sum_le_sum (s:=univ) fun a _ => hh a
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,(cell_law D.bal).total,mul_one] at ht
  exact ht

theorem Profile.to_coarse (D : Profile x P)
    (h : correction x P ≤ exp (-r)*star x + devPrice q r θ g*dev x +
        B*hbar x P + residual x P τ Z)
    (hz : residual x P τ Z ≤ e*dev x + f*hbar x P)
    (hb : B + f ≤ (d:ℝ)/2) :
    Coarse x P ((q:ℝ)*exp (-r)) ((q:ℝ)*(devPrice q r θ g + e)) := by
  have hq : (q:ℝ) ≠ 0 := by linarith only [size D.bal]
  have h₁ : ((q:ℝ)*exp (-r))/q = exp (-r) := by field_simp
  have h₂ : ((q:ℝ)*(devPrice q r θ g + e)) * (dev x/q) = (devPrice q r θ g + e)*dev x := by field_simp
  unfold Coarse
  rw [h₁,h₂]
  linarith only [h,hz,mul_le_mul_of_nonneg_right hb D.hbar_nonneg]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.average_gain
#print axioms PaperB.Overlap107.Profile.to_coarse

