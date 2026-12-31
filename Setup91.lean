module
public import Price91

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84

/-- Original palette Q+1, active palette m+1 and one blank letter.
The number z bounds the number of excluded vertices. -/
structure CountSetup (V α : Type*) [Fintype V] [Fintype α]
    (d M Q m : ℕ) (ℓ C₀ B z : ℝ) : Prop where
  edges : Fintype.card V*d = 2*M
  size : 4*(d+1) ≤ Fintype.card V
  palette : Fintype.card α = m+2
  active : 1 ≤ m
  shrink : m ≤ Q
  large : 32 ≤ Q
  maxQ : Q ≤ d
  scale : scaleD d Q / Q ≤ 1/1000
  largeLog : 20 ≤ log ℓ
  pos : 0 < ℓ
  degree : 8*ℓ ≤ d
  lower : ℓ/2 ≤ (d:ℝ)/Q
  upper : (d:ℝ)/Q ≤ ℓ
  c0 : 4*C₀ ≤ log ℓ
  logq : log ((Q:ℝ)+1) ≤ ℓ
  gain : 100*ℓ ≤ scaleD d Q
  gainF : 15*(1+2*B)*ℓ ≤ strength d Q (log ℓ/2)
  cost : 5*scaleD d Q / sqrt d ≤ ℓ
  rate : Draw84.rate d (Q+1) ≤ -1/((Q:ℝ)+1)
  nonnegB : 0 ≤ B
  nonnegZ : 0 ≤ z

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

def firstSize (c : V → α) (blank : α) (F : Finset V) (z : ℝ) :=
  (Fintype.card V:ℝ) - (exterior c blank).card - F.card - z

def testedSize (c : V → α) (blank : α) (F : Finset V) (B z : ℝ) :=
  firstSize c blank F z - 2*B*F.card

structure Admissible (Q m : ℕ) (ℓ C₀ B z : ℝ) (c : V → α) (blank : α)
    (F : Finset V) : Prop where
  inside : ∀ x ∈ F, c x ≠ blank
  outside : fractionOf (exterior c blank) ≤ C₀/ℓ
  deficit : (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*fractionOf (exterior c blank)
  enough : 4/5*(Fintype.card V:ℝ) ≤ testedSize c blank F B z

def overhead (V α : Type*) [Fintype V] [Fintype α] (d M : ℕ) :=
  4*(d:ℝ)^2 + SlotsBF50.budget (α × Bool × Bool) M +
    (Fintype.card (α × Bool × Bool) : ℝ)^2 * (1 + log (2*(Fintype.card V : ℝ)*d + 1))

def beforeUnion (V α : Type*) [Fintype V] [Fintype α] (d M Q : ℕ) (ℓ z : ℝ) :=
  overhead V α d M + Fintype.card V * exp (-(3*ℓ)) + 11*ℓ*z -
    (4/5)*(Fintype.card V:ℝ)/((Q:ℝ)+1)

end PaperB.Penalty87
