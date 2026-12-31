module
public import Histogram115
public import SimpleBM50

@[expose] public section

/-! A colouring is frozen if every vertex sees all colours other than
its own on its neighbours and never sees its own colour there. The
existing Network.move relation includes self-loops. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {V : Type} {q : ℕ}

def frozen115 (G : Network V) (c : V → Fin q) :=
  ∀ v, (∀ w ∈ G.nb v, c w ≠ c v) ∧ ∀ a ≠ c v, ∃ w ∈ G.nb v, c w = a

theorem frozen115.proper {G : Network V} {c : V → Fin q} (h : frozen115 G c) :
    G.proper c := fun v w hw => ((h v).1 w hw).symm

theorem frozen_legal115 (G : Network V) (s : G.State (Fin q)) :
    frozen115 G s.val ↔ ∀ v, G.legal v s = {s.val v} := by
  constructor
  · intro h v
    ext a
    rw [mem_singleton]
    refine ⟨fun ha => ?_,fun he => he.symm ▸ G.current v s⟩
    by_contra hn
    obtain ⟨w,hw,he⟩ := (h v).2 a hn
    exact (G.allowed v s a).mp ha w hw he.symm
  intro h v
  refine ⟨fun w hw => (s.property v w hw).symm,?_⟩
  intro a ha
  by_contra! hn
  have he := (G.allowed v s a).mpr (fun w hw => (hn w hw).symm)
  rw [h v,mem_singleton] at he
  exact ha he

theorem frozen_move115 [Fintype V] (G : Network V) (s : G.State (Fin q)) :
    frozen115 G s.val ↔ ∀ t, G.move univ s t → t = s := by
  rw [frozen_legal115]
  constructor
  · rintro h _ ⟨v,_,a,ha,rfl⟩
    apply Subtype.ext
    funext w
    by_cases hv : w = v
    · subst w
      rw [G.paint_at ha]
      exact mem_singleton.mp (h v ▸ ha)
    exact G.paint_off _ _ hv
  intro h v
  ext a
  rw [mem_singleton]
  refine ⟨fun ha => ?_,fun he => he.symm ▸ G.current v s⟩
  have he := h _ ⟨v,mem_univ _,a,ha,rfl⟩
  exact (G.paint_at ha).symm.trans (congrArg (fun t : G.State (Fin q) => t.val v) he)

theorem frozen_reach115 [Fintype V] (G : Network V) (s : G.State (Fin q)) :
    frozen115 G s.val ↔ ∀ t, Relation.ReflTransGen (G.move univ) s t → t = s := by
  rw [frozen_move115]
  constructor
  · intro h t ht
    induction ht with
    | refl => rfl
    | tail _ he ih => exact h _ (ih ▸ he)
  exact fun h t ht => h t (.single ht)

theorem frozen_proper115 [Fintype V] (G : Network V) (c : V → Fin q) :
    frozen115 G c ↔ ∃ h : G.proper c, ∀ t, G.move univ ⟨c,h⟩ t → t = ⟨c,h⟩ := by
  constructor
  · exact fun h => ⟨h.proper,(frozen_move115 G ⟨c,h.proper⟩).mp h⟩
  rintro ⟨h,he⟩
  exact (frozen_move115 G ⟨c,h⟩).mpr he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.frozen115.proper
#print axioms PaperB.Overlap107.frozen_legal115
#print axioms PaperB.Overlap107.frozen_move115
#print axioms PaperB.Overlap107.frozen_reach115
#print axioms PaperB.Overlap107.frozen_proper115
