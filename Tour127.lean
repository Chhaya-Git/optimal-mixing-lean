module
public import Pascal126
public import Mathlib.Algebra.Ring.Fin

@[expose] public section

/-! A directed tour starts at a specified port. Index j represents length j+1, allowing loops and double edges. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open scoped Fin.CommRing
variable {V : Type} {d j : ℕ}

abbrev tour127 (V : Type) (d j : ℕ) := Fin (j+1) → V × (Bool → Fin d)

def port127 (x : tour127 V d j) (i : Fin (j+1)) (b : Bool) : V × Fin d :=
  ((x i).1,(x i).2 b)

def good127 (x : tour127 V d j) :=
  Function.Injective (fun i => (x i).1) ∧ ∀ i, (x i).2 false ≠ (x i).2 true

def runs127 (p : V × Fin d → V × Fin d) (x : tour127 V d j) :=
  good127 x ∧ ∀ i, p (port127 x i true) = port127 x (i+1) false

def support127 (x : tour127 V d j) :=
  univ.image (fun z : Fin (j+1) × Bool => port127 x z.1 z.2)

def cycles127 [Fintype V] (p : V × Fin d → V × Fin d) (j : ℕ) :=
  (univ.filter (fun x : tour127 V d j => runs127 p x)).image support127

theorem port_mem127 (x : tour127 V d j) (i : Fin (j+1)) (b : Bool) :
    port127 x i b ∈ support127 x := mem_image.mpr ⟨(i,b),mem_univ _,rfl⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.port_mem127
