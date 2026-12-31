module
public import Letter131

@[expose] public section

/-! Uniform loss for imposing distinct vertices. It is enough to count collisions before testing the colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {K V : Type} [Fintype K] [Fintype V] {q d n : ℕ}

theorem free_eq131 (ρ : Equiv.Perm K) (f : V → marked118 (Fin q) d) :
    compatible130 ρ f = ((univ.filter (joined131 ρ f)).filter free131).card := by
  let e := letters131 K V d
  have he (x : {x : system128 K V d // good128 x}) :
      agrees130 Prod.swap (ports115 f) (endpoints128 x.property ρ) ↔ joined131 ρ f (e x).val := by
    refine forall_congr' fun i => ?_
    change Prod.swap (incoming131 f ((e x).val (ρ i))) =
        Prod.swap (outgoing131 f ((e x).val i)) ↔ _
    rw [Prod.swap_inj]
    exact eq_comm
  refine card_bij (fun x _ => (e x).val) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(he x).mp (mem_filter.mp hx).2⟩,(e x).property⟩
  · exact fun _ _ _ _ h => e.injective (Subtype.ext h)
  intro y hy
  obtain ⟨hy',hf⟩ := mem_filter.mp hy
  obtain ⟨x,hx⟩ := e.surjective ⟨y,hf⟩
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,(he x).mpr ?_⟩,congrArg Subtype.val hx⟩
  rw [hx]
  exact (mem_filter.mp hy').2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.free_eq131
