module
public import TransferE50

@[expose] public section

/-! Restorations for the ordinary and marked kernels. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Root44 Marked44
namespace PinnedE50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {x v y : V} {a i : C} {m k k₀ N : ℕ} {ℓ b p : ℝ}

open TransferE50
variable (G : Network V) (W U : Finset V) (x : V) (σ : G.State C)

lemma ordinary (S : Finset V) (hS : S ⊆ G.nb x \ W) :
    realizes G (Free45.lists G W x σ S) (W.erase x) x S (σ.val x) := by
  intro s
  refine ⟨(Free45.split G W x σ S hS s).1.1,?_,?_,?_⟩
  · intro v hv
    change v ∈ W.erase x at hv
    simp [Free45.lists,hv]
  · intro v hv
    change v ∉ W.erase x at hv
    exact ite_eq_right hv
  intro v hv i
  change v ∉ W.erase x at hv
  rw [Free45.mem_lists hv]
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun y => forall_congr' fun _ => forall_congr' fun hy =>
    by
      change (i ≠ σ.val y) ↔ (i ≠ if y ∈ W.erase x then σ.val y else s.1.val y)
      rw [ite_eq_left hy]

lemma marked (a : ↥(Pins50.lists G U σ x)) :
    realizes G (Moves49.mark (Pins50.free G U) (Pins50.lists G U σ) x a)
      Uᶜ x ((Pins50.free G U).nb x) a.val := by
  intro s
  refine ⟨Pins50.restore G U σ (Moves49.src s),?_,?_,?_⟩
  · intro v hv
    have hu : v ∉ U := mem_compl.mp hv
    simp [Moves49.mark,Pins50.edge,hu,Pins50.lists]
  · intro v hv
    have hu : v ∈ U := by simpa using (show v ∉ Uᶜ from hv)
    exact ite_eq_left hu
  intro v hv i
  have hu : v ∈ U := by simpa using (show v ∉ Uᶜ from hv)
  have hL : i ∈ Pins50.lists G U σ v ↔
      ∀ y ∈ G.nb v, y ∈ Uᶜ → i ≠ (Pins50.restore G U σ (Moves49.src s)).val y := by
    rw [Pins50.lists,ite_eq_left hu,mem_filter,and_iff_right (mem_univ _)]
    exact forall_congr' fun y => forall_congr' fun _ =>
      by simp only [mem_compl]; exact forall_congr' (fun hy => by simp [Pins50.restore,hy])
  by_cases he : v ∈ (Pins50.free G U).nb x
  · rw [Moves49.mark,ite_eq_left he,mem_erase,hL,and_comm]
    exact and_congr Iff.rfl ⟨fun h _ => h,fun h => h he⟩
  rw [Moves49.mark,ite_eq_right he,hL]
  exact (and_iff_left (fun h => (he h).elim)).symm

end PinnedE50
#print axioms PinnedE50.ordinary
#print axioms PinnedE50.marked
