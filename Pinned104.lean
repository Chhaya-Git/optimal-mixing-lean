module
public import GrowWeighted102v103
public import Mark104
public import Transfer104

@[expose] public section

/-! Both weighted estimates for an off-band palette with arbitrary
cap K, using the fixed-scale and grid events on the original graph. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 Flags.Secant.Adaptive
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {d q h N : ℕ}
    {K : ℝ} {U : Finset V}

theorem pinned104 (hg : ready99 d G) (hu : BandSimple103.good G)
    (grid : GridD50.params (log d) price100 (cutoff100 (log d)) N)
    (D : BoundsE50.Bounds G (Fin q) (99/100) (log d) price100
      (limit100 (Fintype.card V) d (log d)) (RangeF50.threshold (log d)) (cutoff100 (log d)) N)
    (F : WideFrame99.Frame G (fun _ => (univ : Finset (Fin q))) (log d) K)
    (hj : ∀ {A : Network V} {L : V → Finset (Fin q)},
      Column50.Induced A G → WideFrame99.Frame A L (log d) K →
      WideJoint101.Hyp A G L reciprocal100_wide radius101_wide (log d)
        (ChooseH50.slack (log d) K radius101_wide) (ChooseH50.cap K radius101_wide) K ∧
        Column50.Cut G (Fintype.card (Fin q)) radius101_wide (log d))
    (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ (log d)^2)
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (σ : G.State (Fin q)) :
    WideJoint101.Weighted102 (Pins50.free G U) (Pins50.lists G U σ)
      radius101_wide (ChooseH50.cap K radius101_wide) (log d) := by
  have hban := Pins50.bans G U σ hc hh (by linarith only [F.min])
  have hf : WideFrame99.Frame (Pins50.free G U) (Pins50.lists G U σ) (log d) K :=
    WideInherit99.frame_of_subgraph F (Pins50.sub G U)
      (fun x => le_trans (le_add_of_nonneg_right zero_le_one) (hban x))
  obtain ⟨B,ht⟩ := hj (Column50.induced G Uᶜ) hf
  have hr := PinnedB50.marked (geometry101_wide hg hw) U (Nat.le_succ _) σ
  have hU : Uᶜ.card ≤ limit100 (Fintype.card V) d (log d) := Nat.le_floor hw
  have hgrid := marked_grid100_wide hu (D.order.trans D.palette) D.grid U σ hU
  refine WideJoint101.weighted102 B ht grid hgrid le_rfl hban hr ?_
  intro κ hκ hk f δ hδ hm
  exact mark104 hf B.size (marked104_fixed D hu U σ hU) hban hκ hk f hδ hm

end PaperB.Redraw93
#print axioms PaperB.Redraw93.pinned104
