module
public import Transfer104
public import GrowApply101v103

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 Flags.Secant.Adaptive
set_option maxHeartbeats 1600000
variable {V : Type*} [Fintype V] {G : Network V} {d q h N : ℕ} {K : ℝ}

/-- The first exposure and the grid both hold for the actual pinning and bans. -/
theorem coarse104 (hg : ready99 d G) (hu : BandSimple103.good G)
    (grid : GridD50.params (log d) price100 (cutoff100 (log d)) N)
    (D : BoundsE50.Bounds G (Fin q) (99/100) (log d) price100
      (limit100 (Fintype.card V) d (log d)) (RangeF50.threshold (log d)) (cutoff100 (log d)) N)
    (F : WideFrame99.Frame G (fun _ => (univ : Finset (Fin q))) (log d) K)
    (hl : 2*AtomBudget50.cap reciprocal100_wide ≤ log d)
    (hh : (h:ℝ) ≤ (log d)^2)
    (W : Finset V) (x : V) (hc : sparseClosed G.nb h (W.erase x))
    (hw : ((W.erase x).card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (i : G.State (Fin q)) (Y : Finset V) (hY : Y ⊆ G.nb x \ W) :
    ReduceB50.ordinary (Free45.cut G (W.erase x)) (Free45.lists G W x i Y)
      reciprocal100_wide (log d) := by
  have H := hg.2.2.2.2.1
  have hs : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact hg.2.2.2.2.2
  have hF := WideInherit99.frame F hc hh i Y
  have hb : Centred45.residual G (exp (log d)) := by
    rw [H.log]
    exact hg.1.2.2.2.2
  have hw' : (W.erase x).card ≤ limit100 (Fintype.card V) d (log d) := Nat.le_floor hw
  have ht := transfer104_fixed D hu hw' (hY.trans sdiff_subset)
    (PinnedE50.ordinary G W x i Y hY)
  have hg' := grid100_wide hu (D.order.trans D.palette) D.grid W x i Y hY hw'
  exact reciprocal_unmarked100_wide hF (Column50.induced G (W.erase x)) hb hs
    (by unfold price100; positivity) le_rfl hl x
    (unmarked100_wide hF hs grid hg' (unmarked104 hF hs ht))

/-- Conditional empirical estimate with a palette-dependent frame constant. -/
theorem empirical104 (hg : ready99 d G) (hu : BandSimple103.good G)
    (grid : GridD50.params (log d) price100 (cutoff100 (log d)) N)
    (D : BoundsE50.Bounds G (Fin q) (99/100) (log d) price100
      (limit100 (Fintype.card V) d (log d)) (RangeF50.threshold (log d)) (cutoff100 (log d)) N)
    (F : WideFrame99.Frame G (fun _ => (univ : Finset (Fin q))) (log d) K)
    (hl : 2*AtomBudget50.cap reciprocal100_wide ≤ log d)
    (hj : ∀ {A : Network V} {L : V → Finset (Fin q)}, Column50.Induced A G →
      WideFrame99.Frame A L (log d) K →
      WideJoint101.Hyp A G L reciprocal100_wide radius101_wide (log d)
        (ChooseH50.slack (log d) K radius101_wide) (ChooseH50.cap K radius101_wide) K ∧
      Column50.Cut G (Fintype.card (Fin q)) radius101_wide (log d))
    (hh : (h:ℝ) ≤ (log d)^2)
    (W : Finset V) (x : V) (hc : sparseClosed G.nb h (W.erase x))
    (hw : ((W.erase x).card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (i : G.State (Fin q)) (Y : Finset V) (hY : Y ⊆ G.nb x \ W) :
    WideStationary99.empirical (Free45.cut G (W.erase x)) (Free45.lists G W x i Y) (log d) := by
  obtain ⟨HJ,ht⟩ := hj (Column50.induced G (W.erase x))
    (WideInherit99.frame F hc hh i Y)
  exact WideJoint101.empirical HJ (regular101_wide hg W x i Y hY hw) ht
    (coarse104 hg hu grid D F hl hh W x hc hw i Y hY)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.coarse104
#print axioms PaperB.Redraw93.empirical104
