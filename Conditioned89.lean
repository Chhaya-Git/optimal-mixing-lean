module
public import Classes89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84
variable {V α : Type*} [Fintype V] [DecidableEq α] [Fintype α]

/-- Product of the uniform histogram averages for the tested source
types of a partial colouring. This is a deterministic estimate on a
table realised by a regular graph satisfying the residual bound.
No random pairing theorem is used in this statement. -/
theorem conditioned_profile [Nonempty V] (G : Network V) (d : ℕ) (c : V → α)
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
    let B := exterior c blank
    let h := log ℓ/2
    let rep := Function.invFun τ
    (∏ i ∈ Y.image τ, classScore G d c F Y (required c blank) (rep i)) ≤
      exp (∑ i ∈ Y.image τ, classCost d c F Y (rep i)) *
      ((p d Q)^Y.card * exp (-(17/100)*scaleD d Q*Y.card*fractionOf B -
        strength d Q h*Y.card*fractionOf F + scaleD d Q*cutError d Y B +
        strength d Q h*cutError d Y F)) := by
  intro τ B h rep
  refine (classes_le G d c F Y (required c blank) (by omega) reg).trans ?_
  exact mul_le_mul_of_nonneg_left
    (profile_product G d c blank F Y reg spec hy hf proper hp hr hQ hd ht hl hl0
      hdℓ ha ha' hb hc hj) (exp_pos _).le

end PaperB.Penalty87
#print axioms PaperB.Penalty87.conditioned_profile
