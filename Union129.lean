module
public import Rows129
public import Slice129

@[expose] public section

/-! The union of the tour supports has at least two ports per site. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open scoped Fin.CommRing
variable {B : Type} [Fintype B] {j : B → ℕ} {d n v : ℕ}
variable {p : Fin n × Fin d → Fin n × Fin d} {x : system128 (pos129 j) (Fin n) d}

def used129 (j : B → ℕ) (x : system128 (pos129 j) (Fin n) d) :=
  univ.biUnion (fun b => support127 (rows129 j (Fin n) d x b))

theorem inside129 (x : system128 (pos129 j) (Fin n) d) (b : B) :
    support127 (rows129 j (Fin n) d x b) ⊆ used129 j x :=
  fun _ hz => mem_biUnion.mpr ⟨b,mem_univ _,hz⟩

theorem extract129 {V : Type} {k : ℕ} {y : tour127 V d k} {z : V × Fin d}
    (hz : z ∈ support127 y) : ∃ i c, port127 y i c = z := by
  obtain ⟨⟨i,c⟩,_,rfl⟩ := mem_image.mp hz
  exact ⟨i,c,rfl⟩

theorem image129 (x : system128 (pos129 j) (Fin n) d) :
    (used129 j x).image Prod.fst = sites128 x := by
  ext a
  constructor
  · intro ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hz
    obtain ⟨i,c,rfl⟩ := extract129 hb
    exact mem_image.mpr ⟨⟨b,i⟩,mem_univ _,rfl⟩
  intro ha
  obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨_,inside129 x b (port_mem127 _ i true),rfl⟩

theorem two_ports129 (hx : fit129 j p x) :
    ∀ a ∈ (used129 j x).image Prod.fst,
      2 ≤ ((used129 j x).filter fun z => z.1 = a).card := by
  rw [image129]
  intro a ha
  obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp ha
  let y := rows129 j (Fin n) d x b
  have hn : port127 y i false ≠ port127 y i true :=
    fun h => (hx.1 b).1.2 i (congrArg (fun z : Fin n × Fin d => z.2) h)
  have he : ({port127 y i false,port127 y i true} : Finset _).card = 2 := by simp [hn]
  refine he.ge.trans (card_le_card ?_)
  intro z hz
  rw [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl <;> exact mem_filter.mpr ⟨inside129 x b (port_mem127 _ _ _),rfl⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.inside129
#print axioms PaperB.Overlap107.image129
#print axioms PaperB.Overlap107.two_ports129
