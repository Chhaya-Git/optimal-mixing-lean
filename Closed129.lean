module
public import Main128
public import Excess128

@[expose] public section

/-! A running tour uses a set of ports closed under the matching. At a vertex it uses exactly the two ports in its record. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open scoped Fin.CommRing
variable {V : Type} {d j : ℕ} {p : V × Fin d → V × Fin d} {x : tour127 V d j}

theorem stable129 (hp : Function.Involutive p) (hx : runs127 p x)
    {z : V × Fin d} (hz : z ∈ support127 x) : p z ∈ support127 x := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hz
  change p (port127 x i b) ∈ support127 x
  cases b
  · have h := hx.2 (i-1)
    rw [sub_add_cancel] at h
    rw [← h,hp]
    exact port_mem127 _ _ _
  rw [hx.2]
  exact port_mem127 _ _ _

theorem at_site129 (hx : good127 x) (i : Fin (j+1)) :
    ((support127 x).filter fun z => z.1 = (x i).1) =
      {port127 x i false,port127 x i true} := by
  ext z
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hz,h⟩
    obtain ⟨⟨k,b⟩,_,rfl⟩ := mem_image.mp hz
    have he : k = i := hx.1 h
    subst k
    cases b
    · exact Or.inl rfl
    exact Or.inr rfl
  rintro (rfl|rfl) <;> exact ⟨port_mem127 _ _ _,rfl⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.stable129
#print axioms PaperB.Overlap107.at_site129
