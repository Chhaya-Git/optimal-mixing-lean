module
public import Planted124

@[expose] public section

/-! Sum the lower bound over ordered slot-colour patterns without changing the chosen vertex colouring. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50 MoveBL50 HistBE50
variable {V : Type} [Fintype V] {n d q m : ℕ} {W : Finset (Slots m → V)}
    {c : V → Fin q} {g : Slots m → Fin q}

def valid124 (c : V → Fin q) (w : Slots m → V) :=
  proper124 (c ∘ w) ∧ covers124 c w

theorem split124 (d : ℕ) (c : V → Fin q) (P : (Slots m → V) → Prop) :
    ((PrefixBL50.words V d m).filter (fun w => valid124 c w ∧ P w)).card =
      ∑ g ∈ (univ.filter (proper124 (m:=m) (q:=q))),
        ((planted124 d c g).filter P).card := by
  let W := (PrefixBL50.words V d m).filter (fun w => valid124 c w ∧ P w)
  have hh : Set.MapsTo (fun w : Slots m → V => c ∘ w) ↑W ↑(univ.filter (proper124 (m:=m) (q:=q))) :=
    fun _ hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1.1⟩
  rw [card_eq_sum_card_fiberwise hh]
  refine sum_congr rfl fun g hg => ?_
  have hp := (mem_filter.mp hg).2
  congr 1
  ext w
  simp only [W,mem_filter,PrefixBL50.words,valid124,planted124,
    mem_univ,true_and]
  by_cases h : c ∘ w = g
  · simp [h,hp,and_assoc]
    exact fun _ _ => HistBE50.mem
  simp [h]

theorem pattern124 [Nonempty V] (hq : 0 < q) (hm : Fintype.card V*d = 2*m)
    (hbig : 4*q*(2*(d+1)*d) ≤ Fintype.card V) (h : large124 c) :
    (((PrefixBL50.words V d m).filter (valid124 c)).card:ℝ)*simpleCost124 d q ≤
      ((PrefixBL50.words V d m).filter (fun w => valid124 c w ∧ Simple w univ)).card := by
  have he := split124 d c (fun _ : Slots m → V => True)
  simp only [and_true,filter_true] at he
  rw [he,split124]
  push_cast
  rw [sum_mul]
  exact sum_le_sum fun _ hg => planted_simple124 hq hm hbig h (mem_filter.mp hg).2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.split124
#print axioms PaperB.Overlap107.pattern124
