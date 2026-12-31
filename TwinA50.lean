module
public import OrdersA50

@[expose] public section

/-! A slot is a vertex and a position in its ordered neighbour list. The opposite slot is uniquely determined. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace TwinA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}
open OrdersA50

abbrev Slot (V : Type*) (d : ℕ) := V × Fin d

def twin (o : Ordered X d) (a : Slot V d) : Slot V d :=
  (target o a.1 a.2,(o.2 (target o a.1 a.2)).symm
    ⟨a.1,(o.1.1.sym _ _).mp (adjacent o a.1 a.2)⟩)

omit [Fintype V]
lemma source (o : Ordered X d) (a : Slot V d) :
    (twin o a).1 = target o a.1 a.2 := rfl

lemma back (o : Ordered X d) (a : Slot V d) :
    target o (twin o a).1 (twin o a).2 = a.1 := by
  exact congrArg Subtype.val ((o.2 (target o a.1 a.2)).apply_symm_apply
    ⟨a.1,(o.1.1.sym _ _).mp (adjacent o a.1 a.2)⟩)

lemma distinct (o : Ordered X d) (v : V) {i j : Fin d}
    (h : target o v i = target o v j) : i=j := (o.2 v).injective (Subtype.ext h)

lemma involution (o : Ordered X d) (a : Slot V d) : twin o (twin o a) = a := by
  have he : (twin o (twin o a)).1 = a.1 := back o a
  refine Prod.ext he ?_
  have hu := back o (twin o a)
  rw [he,source] at hu
  exact distinct _ _ hu

lemma injective : Function.Injective (twin (X:=X) (d:=d)) := by
  intro o p he
  apply OrdersA50.injective
  exact funext fun v => funext fun i => congrArg Prod.fst (congrFun he (v,i))

end TwinA50
#print axioms TwinA50.involution
#print axioms TwinA50.injective
