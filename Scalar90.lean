module
public import Conditioned89
public import Cost90

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84
variable {V α : Type*} [Fintype V] [DecidableEq α] [Fintype α]

/-- Bound uniform over the graphs producing the tested type profile. -/
def scalarBound (d Q : ℕ) (ℓ : ℝ) (c : V → α) (blank : α) (F Y : Finset V) : ℝ :=
  let B := exterior c blank
  let h := log ℓ/2
  exp ((Fintype.card (α × Bool × Bool) : ℝ)^2 *
      (1 + log (2*(Fintype.card V : ℝ)*d + 1))) *
    ((p d Q)^Y.card * exp (-(17/100)*scaleD d Q*Y.card*fractionOf B -
      strength d Q h*Y.card*fractionOf F + scaleD d Q*cutError d Y B +
      strength d Q h*cutError d Y F))

theorem scalarBound_nonneg {d Q : ℕ} (hQ : 0 < Q) (ℓ : ℝ)
    (c : V → α) (blank : α) (F Y : Finset V) :
    0 ≤ scalarBound d Q ℓ c blank F Y :=
  mul_nonneg (exp_pos _).le (mul_nonneg (pow_nonneg (p_nonneg hQ d) _) (exp_pos _).le)

/-- Remove the table-dependent histogram price from conditioned_profile. -/
theorem scalar_profile [Nonempty V] (G : Network V) (d : ℕ) (c : V → α)
    (blank : α) (F Y : Finset V) (reg : ∀ z, (G.nb z).card = d)
    (spec : Centred45.residual G d)
    (hy : ∀ z ∈ Y, c z ≠ blank) (hf : ∀ z ∈ F, c z ≠ blank)
    (proper : ∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x)
    {Q m : ℕ} (hp : Fintype.card α = m+2) (hr : m ≤ Q)
    (hQ : 32 ≤ Q) (hd : Q ≤ d) (ht : scaleD d Q / Q ≤ 1/1000)
    {ℓ C₀ : ℝ} (hl : 20 ≤ log ℓ) (hl0 : 0 < ℓ)
    (hdℓ : 8*ℓ ≤ d) (ha : ℓ/2 ≤ (d:ℝ)/Q) (ha' : (d:ℝ)/Q ≤ ℓ)
    (hb : fractionOf (exterior c blank) ≤ C₀/ℓ) (hc : 4*C₀ ≤ log ℓ)
    (hj : (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*fractionOf (exterior c blank)) :
    let τ := profile c F Y
    let rep := Function.invFun τ
    (∏ i ∈ Y.image τ, classScore G d c F Y (required c blank) (rep i)) ≤
      scalarBound d Q ℓ c blank F Y := by
  intro τ rep
  refine (conditioned_profile G d c blank F Y reg spec hy hf proper hp hr hQ hd ht
    hl hl0 hdℓ ha ha' hb hc hj).trans ?_
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (class_cost_bound d c F Y))
    (mul_nonneg (pow_nonneg (p_nonneg (by omega : 0 < Q) d) _) (exp_pos _).le)

end PaperB.Penalty87
#print axioms PaperB.Penalty87.scalarBound_nonneg
#print axioms PaperB.Penalty87.scalar_profile
