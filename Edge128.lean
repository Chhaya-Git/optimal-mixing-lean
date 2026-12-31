module
public import Main127

@[expose] public section

/-! Group the ports of a tour into prescribed edges. The outgoing port at
index i is paired to the incoming port at the next cyclic index. -/
noncomputable section
open scoped Classical Fin.CommRing
namespace PaperB.Overlap107

variable {V : Type} {d j : ℕ} {x : tour127 V d j}

def edges128 (hx : good127 x) : Fin (j+1) × Bool ↪ V × Fin d where
  toFun z := port127 x (if z.2 then z.1 else z.1+1) z.2
  inj' := by
    rintro ⟨i,b⟩ ⟨k,c⟩ h
    have he : ((if b then i else i+1),b) = ((if c then k else k+1),c) :=
      ports_inj127 hx h
    obtain ⟨hi,rfl⟩ := Prod.mk.inj he
    exact Prod.ext (by cases b <;> simpa using hi) rfl

theorem runs_iff128 (hx : good127 x) (p : V × Fin d → V × Fin d) :
    runs127 p x ↔ ∀ i, p (edges128 hx (i,true)) = edges128 hx (i,false) :=
  ⟨fun h => h.2, fun h => ⟨hx,h⟩⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.edges128
#print axioms PaperB.Overlap107.runs_iff128
