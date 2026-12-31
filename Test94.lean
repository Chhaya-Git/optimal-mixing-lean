module
public import State94
public import Short94
public import Numeric94

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87 Tables92 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {c : V → C} {F : Finset V} {ℓ : ℝ}

def Lists.after (D : Lists c F) (G : Network V) (hl : 2 ≤ ℓ) (S : Finset V)
    (P : (V → C) → V → Prop) : ℝ :=
  ∑ x ∈ S, D.kernel G hl x (fun s => ind (P s x))

/-- The local inequality of §8, after multiplying both sides by n.
The event P is tested only at the centre of each redraw. -/
def Lists.localTest (D : Lists c F) (G : Network V) (hl : 2 ≤ ℓ) (S : Finset V)
    (P : (V → C) → V → Prop) (fmin : ℝ) : Prop :=
  |((S.filter (P c)).card:ℝ) - D.after G hl S P| ≤ Fintype.card V*fmin/10

def short (G : Network V) (blank : C) (A : V → Finset C)
    (b : ℝ) (s : V → C) (x : V) := (size G blank A s x:ℝ) < b

def manyShort (G : Network V) (blank : C) (A : V → Finset C)
    (b : ℝ) (s : V → C) : Prop :=
  2*(Fintype.card V:ℝ)/1000 < ((active s blank).filter (short G blank A b s)).card

def columns (D : Lists c F) (ℓ : ℝ) :=
  ∀ i, ∑ y, D.weight y i ≤ 5*Fintype.card V*ℓ/exp ℓ

end PaperB.Redraw93
