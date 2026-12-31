module
public import Uniform90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]

/-- One prescribed partial colouring, two prescribed flags, and a cap
on the total number of changeable sole blockers across the tested vertices. -/
def profileEvent (d : ℕ) (c : V → α) (blank : α) (F Y : Finset V)
    (L : ℝ) (G : Network V) : Prop :=
  Centred45.residual G d ∧
  (∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x) ∧
  (∀ x ∈ Y, ∀ i ∈ required c blank x, 0 < neighbourCount G c x i) ∧
  (∑ x ∈ Y, (released G c F (required c blank) x : ℝ)) ≤ L

/-- Section 7, fixed data. The left side is the probability of a graph
event under the uniform simple regular ensemble. M counts edges,
Q=q-1 and m=p-1. The probability still needs to be summed over the data. -/
theorem fixed_profile {d M : ℕ} (c : V → α) (blank : α) (F Y : Finset V) (L : ℝ)
    (h : Fintype.card V*d = 2*M) (hn : 4*(d+1) ≤ Fintype.card V)
    (hy : ∀ z ∈ Y, c z ≠ blank) (hf : ∀ z ∈ F, c z ≠ blank)
    {Q m : ℕ} (hp : Fintype.card α = m+2) (hr : m ≤ Q)
    (hQ : 32 ≤ Q) (hd : Q ≤ d) (ht : scaleD d Q / Q ≤ 1/1000)
    {ℓ C₀ : ℝ} (hl : 20 ≤ log ℓ) (hl0 : 0 < ℓ)
    (hdℓ : 8*ℓ ≤ d) (ha : ℓ/2 ≤ (d:ℝ)/Q) (ha' : (d:ℝ)/Q ≤ ℓ)
    (hb : fractionOf (exterior c blank) ≤ C₀/ℓ) (hc : 4*C₀ ≤ log ℓ)
    (hj : (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*fractionOf (exterior c blank)) :
    EnsembleY50.uniform d (profileEvent d c blank F Y L) ≤
      exp (4*(d:ℝ)^2+L) * (properCost c blank M * scalarBound d Q ℓ c blank F Y) := by
  refine uniform_lift c blank F Y (required c blank) _
    (scalarBound_nonneg (by omega : 0 < Q) ℓ c blank F Y) (by omega) h hn (by omega)
    (fun _ he => he.2.1) ?_ ?_
  · intro G he
    exact score_lower G c F Y (required c blank) he.2.2.1 he.2.2.2
  · intro G reg he
    exact scalar_profile G d c blank F Y reg he.1 hy hf he.2.1 hp hr hQ hd ht
      hl hl0 hdℓ ha ha' hb hc hj

end PaperB.Penalty87
#print axioms PaperB.Penalty87.fixed_profile
