module
public import FlagsEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! A finite weighted maximum principle for an entropy inequality.
    All norms and entropies use the original weights, also on a support. -/

noncomputable section
open Real Filter Set Topology
namespace Flags
namespace Secant

variable {Ω : Type*} [Fintype Ω]
abbrev Op (Ω : Type*) := (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)
def pair (p f g : Ω → ℝ) := ∑ i, p i * (f i * g i)
def mass (p f : Ω → ℝ) := tot p (fun i => f i ^ 2)
def entropy (p f : Ω → ℝ) := ent p (fun i => f i ^ 2)
def flow (p f g : Ω → ℝ) := ∑ i, p i * (g i * (f i * log (f i ^ 2)))
def supported (D : Set Ω) (f : Ω → ℝ) := ∀ i, i ∉ D → f i = 0
def gap (p : Ω → ℝ) (A : Op Ω) (M L : ℝ) (f : Ω → ℝ) :=
  entropy p f - M * pair p f (A f) - L * mass p f
def bound (p : Ω → ℝ) (D : Set Ω) (A : Op Ω) (M L : ℝ) :=
  ∀ f, supported D f → entropy p f ≤ M * pair p f (A f) + L * mass p f

variable {p f g : Ω → ℝ} {D : Set Ω} {A : Op Ω} {M L : ℝ}

lemma pair_comm (p f g : Ω → ℝ) : pair p f g = pair p g f := by
  unfold pair
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (f i)]

lemma pair_self (p f : Ω → ℝ) : pair p f f = mass p f := by
  simp only [pair, mass, tot, sq]

end Secant
end Flags
