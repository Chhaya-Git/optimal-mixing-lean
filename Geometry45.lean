module
public import Shape45
public import Cutoff45
public import Groups45
public import Levels44

@[expose] public section

/-! # Counting the children in the deterministic recursion

A direction is given by the current vertex and its optional parent.
The parent equals the current vertex if no neighbour is held as parent.
-/
noncomputable section
open scoped Classical
open Finset PaperB Independent44 Shape45
namespace Geometry45

variable {V : Type*}

def Cdir (G : Network V) (x : V) (u : V × V) : Finset (V × V) :=
  (I G u.1 u.2 x).image (fun y => (y,u.1))

theorem count (G : Network V) (x : V) (u : V × V) (P : V × V → Prop) [DecidablePred P] :
    ((Cdir G x u).filter P).card =
      ((I G u.1 u.2 x).filter (fun y => P (y,u.1))).card := by
  rw [Cdir, filter_image]
  exact card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)

theorem children_card (G : Network V) (x : V) (u : V × V) :
    (Cdir G x u).card = (I G u.1 u.2 x).card :=
  card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)

theorem children_le (G : Network V) (x : V) (u : V × V) :
    (Cdir G x u).card ≤ (G.nb u.1).card := by
  rw [children_card]
  exact card_le_card (fun _ hj => I_mem G hj)

end Geometry45
#print axioms Geometry45.count
#print axioms Geometry45.children_le
