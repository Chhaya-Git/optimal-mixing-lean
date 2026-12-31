module
public import Sum96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Z S : Finset V} {m u : ℝ} {x : V}

variable {d ℓ B H H' v : ℝ}

namespace Ladder96
variable (P : Ladder96 ℓ B)


theorem sizes [Nonempty V] (h : Frame96 G A Z d ℓ B)
    (hz : (Z.card:ℝ) ≤ Fintype.card V/(d*ℓ^10))
    (hc : ObserveU50.Classes G ℓ) (hs : Admissible G blank A s) (i : C)
    (hb : P.smallMeans G blank A Z m s)
    (hr : ∀ u ∈ P.levels, |∑ x ∈ tested s blank Z, gridError G blank A Z m u x s| ≤
      Fintype.card V/ℓ^20)
    (h₁ : |∑ x ∈ tested s blank Z, gridError G blank A Z 2 P.first x s| ≤ Fintype.card V/ℓ^20)
    (h₂ : |∑ x ∈ tested s blank Z, colourError G blank A Z P.first P.last i x s| ≤
      Fintype.card V/(d*ℓ^5)) :
    ((marked G blank A Z P.last s).card:ℝ) ≤ Fintype.card V/ℓ^16 ∧
    (((marked G blank A Z P.last s).filter fun x => s x = i).card:ℝ) ≤
      Fintype.card V/(d*ℓ^4) := by
  obtain ⟨hw,hinv⟩ := P.grid_budget h (P.gridCounts h hz hb hr)
  have hlow := h.early P.Hge P.first_mean hw hinv
  have hall := aggregate_all h.large h.degree hz h.masks (P.last_big.trans P.order) h₁ hlow
  have hlow' := h.late P.first_big P.Kge P.wide P.last_mean hall
  have husers := active_users hc s blank hs.proper (tested s blank Z)
    (fun _ hx => mem_active.mp (mem_sdiff.mp hx).1) i
  have hi (y : V) : ind (s y = i) = if s y = i then 1 else 0 := by
    by_cases hy : s y = i <;> simp [ind,hy]
  simp only [hi,sum_boole,← h.degree] at husers
  exact ⟨(Nat.cast_le.mpr (card_le_card (marked_mono P.order))).trans hall,
    aggregate_colour h.large h.degree hz h.masks P.last_big i husers h₂ hlow'⟩

/-- The two Section 9 targets hold in a single reachable state for
each prescribed colour. The first grid's prediction bound remains
a graph hypothesis. No union over components or colours is needed. -/
theorem reach [Nonempty V] {d : ℕ}
    (h : Frame96 G A Z d ℓ B) (hd : 1 < d) (hr : ∀ x, (G.nb x).card = d)
    (hn : (d:ℝ)^6*ℓ ≤ Fintype.card V)
    (hz : (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*ℓ^10))
    (hc : ObserveU50.Classes G ℓ) (hs : Admissible G blank A s)
    (F : Finset (Class G blank A s))
    (hf : (F.card:ℝ) ≤ 6404*(d:ℝ)^5*ℓ^2/Fintype.card V * Fintype.card (Class G blank A s))
    (hpred : ∀ w ∉ F, P.smallMeans G blank A Z m w.val) (i : C) :
    ∃ t, Reach G blank A s t ∧
      ((marked G blank A Z P.last t).card:ℝ) ≤ Fintype.card V/ℓ^16 ∧
      (((marked G blank A Z P.last t).filter fun x => t x = i).card:ℝ) ≤
        Fintype.card V/((d:ℝ)*ℓ^4) := by
  have hl : log (d:ℝ) = ℓ := by rw [h.degree,log_exp]
  subst ℓ
  obtain ⟨w,hf',hg,h₁,h₂⟩ := select96 hs (tested s blank Z) Z m hr hd h.large P.levels
    P.levels_bound hn F hf i 2 P.first P.first P.last
  have he : tested w.val blank Z = tested s blank Z := by rw [tested,tested,w.property.active_eq]
  rw [← he] at hg h₁ h₂
  exact ⟨w.val,w.property,P.sizes h hz hc (w.property.valid hs) i (hpred w hf') hg h₁ h₂⟩

end Ladder96
end PaperB.Redraw93
#print axioms PaperB.Redraw93.Ladder96.sizes
#print axioms PaperB.Redraw93.Ladder96.reach
