module
public import Mean143

@[expose] public section

/-! Class sizes and the independent-set estimate used for the entropy lower bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant Results110
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} {K : ℝ}

def block144 (i : Fin q) (s : G.State (Fin q)) := univ.filter (fun v => s.val v = i)

def size144 (i : Fin q) (s : G.State (Fin q)) : ℝ := (block144 i s).card

def short144 (d : ℕ) (i : Fin q) (s : G.State (Fin q)) : ℝ :=
  if (d:ℝ)*size144 i s < ((d:ℝ)/q-1)*Fintype.card V then 1 else 0

def extra144 (G : Network V) (I : Finset V) :=
  univ.filter (fun v => v ∉ I ∧ ∀ u ∈ G.nb v, u ∉ I)

def cover144 (G : Network V) (d q : ℕ) (B : ℝ) :=
  ∀ I : Finset V, Independent44.Indep G I →
    ((d:ℝ)/q-1)*Fintype.card V ≤ (d:ℝ)*I.card → ((extra144 G I).card:ℝ) ≤ B

def cost144 (G : Network V) (f : G.State (Fin q) → ℝ) :=
  ∑ x, ∑ s, G.uniform s * (f s - G.draw x f s)^2

theorem short_nn144 (d : ℕ) (i : Fin q) (s : G.State (Fin q)) : 0 ≤ short144 d i s := by
  unfold short144
  split <;> norm_num

end PaperB.Overlap107
#print axioms PaperB.Overlap107.short_nn144
