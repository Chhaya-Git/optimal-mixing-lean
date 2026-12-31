module
public import Kernel131

@[expose] public section

/-! Keep the two ports at each position distinct, but allow repeated sites in the relaxed count. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {K V : Type} [Fintype K] [Fintype V] {q d n : ℕ}

abbrev letter131 (V : Type) (d : ℕ) := V × (Bool ↪ Fin d)

def incoming131 (f : V → marked118 (Fin q) d) (u : letter131 V d) : Cell q :=
  ((f u.1).2 (u.2 false),(f u.1).1)

def outgoing131 (f : V → marked118 (Fin q) d) (u : letter131 V d) : Cell q :=
  ((f u.1).1,(f u.1).2 (u.2 true))

def joined131 (ρ : Equiv.Perm K) (f : V → marked118 (Fin q) d)
    (x : K → letter131 V d) := ∀ i, outgoing131 f (x i) = incoming131 f (x (ρ i))

def relaxed131 (ρ : Equiv.Perm K) (f : V → marked118 (Fin q) d) :=
  (univ.filter (joined131 ρ f)).card

def free131 (x : K → letter131 V d) := Function.Injective (fun i => (x i).1)

def letters131 (K V : Type) (d : ℕ) :
    {x : system128 K V d // good128 x} ≃ {x : K → letter131 V d // free131 x} where
  toFun x := ⟨fun i => ((x.1 i).1,⟨(x.1 i).2,port_pair128 x.2 i⟩),x.2.1⟩
  invFun y := ⟨fun i => ((y.1 i).1,(y.1 i).2),y.2,fun i h =>
    Bool.false_ne_true ((y.1 i).2.injective h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.letters131
