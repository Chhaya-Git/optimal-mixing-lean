module
public import SimpleBM50

@[expose] public section

/-! Swapping two slots with the same ordered colours preserves all
neighbour-colour witnesses, even if the resulting graph is not simple. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset SlotsBF50 EdgeBL50 MoveBL50

def covers124 {V : Type} {q m : ℕ} (c : V → Fin q) (w : Slots m → V) : Prop :=
  ∀ v b, b ≠ c v → ∃ s, w s = v ∧ c (w (mate s)) = b

def fits124 {q m : ℕ} (g : Slots m → Fin q) (i : Fin m) : Finset (Slots m) :=
  univ.filter (fun t => g t = g (i,true) ∧ g (mate t) = g (i,false))

theorem moved124 {V : Type} {q m : ℕ} {c : V → Fin q} {w : Slots m → V}
    {g : Slots m → Fin q} {i : Fin m} {t : Slots m} (h : covers124 c w)
    (hg : c ∘ w = g) (ht : t ∈ fits124 g i) :
    c ∘ move w i t = g ∧ covers124 c (move w i t) := by
  have hi := (mem_filter.mp ht).2
  have keep : ∀ f : Slots m → Fin q, f t = f (i,true) →
      ∀ s, f (Equiv.swap (i,true) t s) = f s := by
    intro f hf s
    by_cases hs : s = (i,true)
    · rw [hs,Equiv.swap_apply_left,hf]
    by_cases ht' : s = t
    · rw [ht',Equiv.swap_apply_right,hf]
    rw [Equiv.swap_apply_of_ne_of_ne hs ht']
  have hm : c ∘ move w i t = g := by
    funext s
    exact (congrFun hg _).trans (keep g hi.1 s)
  refine ⟨hm,?_⟩
  intro v b hb
  obtain ⟨s,hs,hn⟩ := h v b hb
  refine ⟨Equiv.swap (i,true) t s,by simp [move,hs],?_⟩
  exact (congrFun hm _).trans
    ((keep (g ∘ mate) hi.2 s).trans ((congrFun hg _).symm.trans hn))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.moved124
