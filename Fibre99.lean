module
public import Restore99
public import Route99
public import Target99

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real Penalty87 Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V C : Type*} {G : Network V} {B : Finset C} {S U : Finset V}
    {d q j p h : ℕ} {ℓ C₀ : ℝ}

variable [Fintype V]

/-- Reachability within each feasible prescription. The moves are the
original single-site Glauber moves, allowed at all sites of U. -/
theorem connect99 [Fintype C] (hg : ready99 d G)
    (hq : eligible d (log d) (Fintype.card C))
    (hc : sparseClosed G.nb h Uᶜ) (hk : h+4 ≤ RangeF50.threshold (log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (s a : G.State C) (he : G.pin U s = G.pin U a) :
    ReflTransGen (G.move U) s a := by
  have H := hg.2.2.2.2.1
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  obtain ⟨hql,_,hscale,hload⟩ := compare99 H hq
  have hres := reserve99 H.min hscale
  obtain ⟨A,t,hA,ht,hs⟩ := target99 hg.2.2.2.1 hg.1.2.2.2.2 H.log.symm H.min
    hql hload hres hg.2.2.1 hw hc (threshold99 H.min hk) s
  exact join99 (canClear99 hg hq hc hk hw) hA ht hs he

theorem exists99 (hg : ready99 d G) (hq : eligible d (log d) q) :
    Nonempty (G.State (Fin q)) := by
  have H := hg.2.2.2.2.1
  have hres := reserve99 H.min (compare99 H hq).2.2.1
  obtain ⟨s⟩ := hg.2.2.1
  let k := spare99 (comparison99 d (log d))
  have hk : k ≤ q := by unfold k; omega
  let f : Fin k ↪ Fin q := Fin.castLEEmb hk
  exact ⟨⟨f ∘ s.val,fun x y hy h => s.property x y hy (f.injective h)⟩⟩

/-- An explicit range of choices for the closure threshold. -/
theorem closed_cutoff99 {α : ℝ} (hl : 10^36 ≤ ℓ)
    (ha : 0 ≤ α) (hb : α ≤ 1/2000) :
    ⌊α*ℓ⌋₊+4 ≤ RangeF50.threshold ℓ := by
  have hl' : 0 ≤ ℓ := by linarith only [hl]
  apply Nat.le_floor
  push_cast
  linarith only [Nat.floor_le (mul_nonneg ha hl'),mul_le_mul_of_nonneg_right hb hl',hl]

end PaperB.Clear97
#print axioms PaperB.Clear97.connect99
#print axioms PaperB.Clear97.exists99
#print axioms PaperB.Clear97.closed_cutoff99
