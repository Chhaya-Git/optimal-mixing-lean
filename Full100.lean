module
public import Start100
public import Union100

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Penalty87 Clear97
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q h m : ℕ}
    {ℓ r : ℝ} {W Y Z : Finset V} {x : V}


/-- A bound for all completely coloured assignments. No connectivity of
the pinned system is assumed. Each component pays the same error rate. -/
theorem full100 (hg : component_bound d 100 G)
    (hl : 0 < log (d:ℝ)) (hq : eligible d (log d) q)
    (A : V → Finset (Option (Fin q)))
    (hz : (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*(log d)^10))
    (ha : ∀ v ∉ Z, A v = univ) :
    mass (fun t : Whole100 G A => bad100 G A (cutoff100 (log d)) t.val) ≤
    6404*(d:ℝ)^5*(log d)^2/Fintype.card V * Fintype.card (Whole100 G A) := by
  apply union100
  intro s
  have h0 : exterior s.val none = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    s.property.2 x (mem_filter.mp hx).2
  have hj : 0 < deletionLimit q := by
    have hh := hq.1
    unfold deletionLimit
    omega
  obtain ⟨E,he,hgood,_⟩ := hg q hq 0 hj s.val Z A s.property.1 hz ha
    (by rw [h0]; simp [fractionOf]; positivity) (by rw [h0]; simp [fractionOf])
  rw [mass_eq_card]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) he
  intro w hw
  by_contra hnot
  exact bad100_of (fun x => mt (w.property.blank_eq x).mp (s.property.2 x))
    (mem_filter.mp hw).2 (hgood w hnot)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.full100
