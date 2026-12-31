module
public import Cross117

@[expose] public section

/-! Any two centres have a common neighbour, even in the compatibility graph for pairs of colours. The same argument allows the centres to coincide. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {q : ℕ}

theorem third_one118 (hq : 3 ≤ q) (a b : Fin q) :
    ∃ c, c ∈ oneN117 a ∧ c ∈ oneN117 b := by
  have hp : 0 < ((univ.erase a).erase b).card := by
    by_cases h : b ∈ univ.erase a
    · rw [card_erase_of_mem h,card_erase_of_mem (mem_univ a),card_univ,Fintype.card_fin]
      omega
    rw [erase_eq_of_notMem h]
    have h' := card_erase_of_mem (mem_univ a)
    rw [card_univ,Fintype.card_fin] at h'
    omega
  obtain ⟨c,hc⟩ := card_pos.mp hp
  exact ⟨c,(mem_erase.mp hc).2,(one_mem117 b c).mpr (mem_erase.mp hc).1⟩

theorem third_two118 (hq : 3 ≤ q) (a b : Cell q) :
    ∃ c, c ∈ twoN117 a ∧ c ∈ twoN117 b := by
  obtain ⟨i,ha,hb⟩ := third_one118 hq a.1 b.1
  obtain ⟨j,hc,hd⟩ := third_one118 hq a.2 b.2
  exact ⟨(i,j),mem_product.mpr ⟨ha,hc⟩,mem_product.mpr ⟨hb,hd⟩⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.third_one118
#print axioms PaperB.Overlap107.third_two118
