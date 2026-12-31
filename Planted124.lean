module
public import Iterate124

@[expose] public section

/-! A lower bound for simplicity conditional on all vertex and opposite slot colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50 MoveBL50 HistBE50
variable {V : Type} [Fintype V] {n d q m : ℕ} {W : Finset (Slots m → V)}
    {c : V → Fin q} {g : Slots m → Fin q}

def large124 (c : V → Fin q) :=
  ∀ b, Fintype.card V ≤ 2*q*(univ.filter fun v => c v = b).card

def proper124 (g : Slots m → Fin q) := ∀ i, g (i,false) ≠ g (i,true)

def planted124 (d : ℕ) (c : V → Fin q) (g : Slots m → Fin q) :=
  univ.filter fun w : Slots m → V =>
    freq w = (fun _ => d) ∧ c ∘ w = g ∧ covers124 c w

theorem enough124 (h : large124 c) (hp : proper124 g)
    {w : Slots m → V} (hw : c ∘ w = g) (hc : covers124 c w) (i : Fin m) :
    Fintype.card V ≤ 2*q*(fits124 g i).card := by
  have hs : (univ.filter fun v => c v = g (i,true)) ⊆ (fits124 g i).image w := by
    intro v hv
    have he := (mem_filter.mp hv).2
    obtain ⟨s,hs,ht⟩ := hc v (g (i,false)) (he.symm ▸ hp i)
    refine mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,?_,?_⟩,hs⟩
    · rw [←show c (w s) = g s from congrFun hw s,hs,he]
    exact (congrFun hw (mate s)).symm.trans ht
  exact (h _).trans (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_image_le))

theorem planted_simple124 [Nonempty V] (hq : 0 < q) (hm : Fintype.card V*d = 2*m)
    (hbig : 4*q*(2*(d+1)*d) ≤ Fintype.card V)
    (h : large124 c) (hp : proper124 g) :
    ((planted124 d c g).card:ℝ)*simpleCost124 d q ≤
      ((planted124 d c g).filter (fun w => Simple w univ)).card := by
  rcases (planted124 d c g).eq_empty_or_nonempty with he|⟨w,hw⟩
  · simp [he]
  obtain ⟨_,hg,hc⟩ := (mem_filter.mp hw).2
  refine iterate124 Fintype.card_pos hq hm hbig (fun _ hu => (mem_filter.mp hu).2.1)
    (fits124 g) (enough124 h hp hg hc) ?_
  intro i u hu t ht
  obtain ⟨hf,hg',hc'⟩ := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_univ _,(MoveBL50.law u i t).trans hf,moved124 hc' hg' ht⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.enough124
#print axioms PaperB.Overlap107.planted_simple124
