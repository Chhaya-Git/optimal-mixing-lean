module
public import Choices90
public import Error90
public import Positive84

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {d Q : ℕ} {ℓ k : ℝ}

theorem uniform_coverage_le_one (hq : 0 < Q) (d : ℕ) : p d Q ≤ 1 := by
  rw [p_eq_surjective_fraction d Q hq]
  let f : Fin d → Fin Q := fun _ => ⟨0,hq⟩
  have h : (0 : ℝ) < Fintype.card (Fin d → Fin Q) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨f⟩)
  exact (div_le_one h).mpr (Nat.cast_le.mpr (Fintype.card_subtype_le _))

theorem strength_range (hq : 0 < Q) (d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ strength d Q h ∧ strength d Q h ≤ scaleD d Q := by
  have hp : (1 : ℝ) ≤ Q := by exact_mod_cast hq
  have hd : 0 ≤ scaleD d Q := by
    have hx := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hp)
    rw [div_one] at hx
    unfold scaleD
    positivity
  have hu : h / ((d:ℝ)/Q + h) ≤ 1 := by
    rcases hh.eq_or_lt with he|he
    · simp [← he]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
  unfold strength
  constructor
  · positivity
  · linarith only [hd, mul_le_mul_of_nonneg_left hu hd]

/-- Uniform exponent for all tested sets with at least k vertices. -/
def profileExponent (d Q : ℕ) (ℓ : ℝ) (c : V → α) (blank : α) (F : Finset V) (k : ℝ) :=
  let B := exterior c blank
  let D := scaleD d Q
  let θ := strength d Q (log ℓ/2)
  (Fintype.card (α × Bool × Bool) : ℝ)^2 * (1 + log (2*(Fintype.card V : ℝ)*d + 1)) +
    (k*log (p d Q) + (-(17/100)*D*k*fractionOf B - θ*k*fractionOf F +
      5*D*((B.card : ℝ)+F.card+2*((Fintype.card V : ℝ)-k))/sqrt d))

theorem scalar_uniform (c : V → α) (blank : α) (F Y : Finset V)
    (hq : 0 < Q) (hd : Q ≤ d) (hl : 0 ≤ log ℓ) (hk : k ≤ Y.card) :
    scalarBound d Q ℓ c blank F Y ≤ exp (profileExponent d Q ℓ c blank F k) := by
  let B := exterior c blank
  obtain ⟨hθ,hD⟩ := strength_range hq d (div_nonneg hl (by norm_num : (0:ℝ) ≤ 2))
  have h0 := hθ.trans hD
  have h₁ := log_nonpos (p_pos hq hd).le (uniform_coverage_le_one hq d)
  have h₂ : -(17/100)*scaleD d Q * fractionOf B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h0)
      (by unfold fractionOf; positivity)
  have h₃ : 0 ≤ strength d Q (log ℓ/2) * fractionOf F :=
    mul_nonneg hθ (by unfold fractionOf; positivity)
  have h₄ : (Yᶜ.card:ℝ) ≤ (Fintype.card V:ℝ)-k := by
    have he : (Yᶜ.card:ℝ) + Y.card = Fintype.card V := by exact_mod_cast card_compl_add_card Y
    linarith only [he,hk]
  have he := (cutError_combined (lt_of_lt_of_le hq hd) Y B F hθ hD).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2)))
      (by positivity)) (sqrt_nonneg _))
  have hp : (p d Q)^Y.card = exp (Y.card * log (p d Q)) := by
    rw [exp_nat_mul,exp_log (p_pos hq hd)]
  simp only [scalarBound,profileExponent,hp,← exp_add]
  apply exp_le_exp.mpr
  apply add_le_add le_rfl
  apply add_le_add (mul_le_mul_of_nonpos_right hk h₁)
  unfold B at he h₂
  linarith only [he,mul_le_mul_of_nonpos_left hk h₂,mul_le_mul_of_nonneg_left hk h₃]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.scalar_uniform
