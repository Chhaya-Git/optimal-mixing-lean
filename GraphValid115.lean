module
public import Realise115
public import GraphValidBase115

@[expose] public section

/-! In a simple deal the opposite ends of a vertex's labelled ports
enumerate exactly its neighbours. Therefore a frozen colouring is
equivalent to validity of every decorated word. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset SlotsBF50
set_option maxHeartbeats 1500000
variable {V : Type} [Fintype V] {q d m : ℕ}
variable (e : Deals V d m) (σ : Equiv.Perm (V × Fin d))
    (hs : EdgeBL50.Simple (source (e.trans σ)) univ)
include hs

theorem port_neighbour115 (v w : V) :
    w ∈ (GraphBM50.network (source (e.trans σ))).nb v ↔
      ∃ i, (mate115 e σ (v,i)).1 = w := by
  rw [GraphBM50.network,EdgeBL50.adjacent hs]
  constructor
  · rintro ⟨s,hv,hw⟩
    have he : (v,(e.trans σ s).2) = e.trans σ s := Prod.ext hv.symm rfl
    refine ⟨(e.trans σ s).2,?_⟩
    rw [he]
    change source (e.trans σ) (EdgeBL50.mate ((e.trans σ).symm (e.trans σ s))) = w
    rw [Equiv.symm_apply_apply]
    exact hw
  rintro ⟨i,hi⟩
  exact ⟨(e.trans σ).symm (v,i),by simp [source],hi⟩

theorem frozen_iff115 (c : V → Fin q) :
    frozen115 (GraphBM50.network (source (e.trans σ))) c ↔
      ∀ v, validOne114 (decorate115 e σ c v).1 (decorate115 e σ c v).2 := by
  constructor
  · intro h v
    refine ⟨fun i => (h v).1 _ ((port_neighbour115 e σ hs v _).mpr ⟨i,rfl⟩),?_⟩
    intro a ha
    obtain ⟨w,hw,he⟩ := (h v).2 a ha
    obtain ⟨i,rfl⟩ := (port_neighbour115 e σ hs v w).mp hw
    exact ⟨i,he⟩
  intro h v
  constructor
  · intro w hw
    obtain ⟨i,rfl⟩ := (port_neighbour115 e σ hs v w).mp hw
    exact (h v).1 i
  intro a ha
  obtain ⟨i,hi⟩ := (h v).2 a ha
  exact ⟨_,(port_neighbour115 e σ hs v _).mpr ⟨i,rfl⟩,hi⟩

theorem frozen_pair115 (c : V → Cell q) :
    (frozen115 (GraphBM50.network (source (e.trans σ))) (fun v => (c v).1) ∧
      frozen115 (GraphBM50.network (source (e.trans σ))) (fun v => (c v).2)) ↔
      ∀ v, valid (decorate115 e σ c v).1 (decorate115 e σ c v).2 := by
  rw [frozen_iff115 e σ hs,frozen_iff115 e σ hs,←forall_and]
  exact forall_congr' fun v => (valid_join111 (c v)
    (decorate115 e σ (fun y => (c y).1) v).2
    (decorate115 e σ (fun y => (c y).2) v).2).symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.port_neighbour115
#print axioms PaperB.Overlap107.frozen_iff115
#print axioms PaperB.Overlap107.frozen_pair115
