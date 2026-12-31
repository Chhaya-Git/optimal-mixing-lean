module
public import Shuffle90
public import Average90
public import Weighted90

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset SlotsBF50 HistBE50
variable {V I : Type*} [Fintype V] (d m : ℕ) (t : V → I)

/-- Deals realising a prescribed word of source types. -/
def fibre (w : Slots m → I) : Finset (Deals V d m) :=
  univ.filter fun e => t ∘ source e = w

theorem fibre_mem (w : Slots m → I) (e : Deals V d m) :
    e ∈ fibre d m t w ↔ t ∘ source e = w := by simp [fibre]

theorem slot_count (z : V) (e : Deals V d m) (i : I) :
    freq (observed d m t z e) i =
      ∑ s ∈ univ.filter (fun s => (t ∘ source e) s = t z),
        if (t ∘ source e) (opposite m s) = i then 1 else 0 := by
  rw [HistBE50.sum]
  refine sum_bij (fun b _ => e.symm (stubIn d t z b)) ?_ ?_ ?_ ?_
  · intro b _
    have hb := in_class d t z b
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [Function.comp_apply,source,Equiv.apply_symm_apply]
    exact hb
  · intro a _ b _ h
    exact (stubIn d t z).injective (e.symm.injective h)
  · intro s hs
    have h : t (e s).1 = t z := (mem_filter.mp hs).2
    let b : Positions d t z := (⟨(e s).1,mem_filter.mpr ⟨mem_univ _, h⟩⟩,(e s).2)
    exact ⟨b,mem_univ _,e.symm_apply_apply s⟩
  · intro b _
    rfl

theorem same_hist (e u : Deals V d m) (he : t ∘ source u = t ∘ source e) (z : V) :
    freq (observed d m t z u) = freq (observed d m t z e) := by
  funext i
  rw [slot_count,slot_count,he]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.same_hist
