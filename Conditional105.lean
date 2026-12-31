module
public import Join105
public import Reciprocal105
public import Coarse104

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

open Flags.Secant.Adaptive Spectral45


variable {c : ℝ} {h : ℕ}
theorem cut_typical105 (hg : ready99 d G)
    (F : High105.Frame G (fun _ => (univ : Finset (Fin q))) (log d) (c*log d))
    (hW : sparseClosed G.nb h (W.erase x)) (hh : (h:ℝ) ≤ (log d)^2)
    (t : G.State (Fin q)) (S : Finset V) (hS : S ⊆ G.nb x \ W)
    (y : V) (hy : y ∉ W)
    (hem : High105.typical (Free45.cut G (W.erase x)) (Free45.lists G W x t S) (log d) (c*log d)) :
    4 * (G.shortList y (G.banned W x t S)).card ≤ (G.banned W x t S).card := by
  have H := hg.2.2.2.2.1
  have spec : Centred45.residual G (exp (log d)) := by rw [H.log]; exact hg.1.2.2.2.2
  have hn : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact hg.2.2.2.2.2
  have hsub := (Column50.induced G (W.erase x)).1
  obtain ⟨hb,he⟩ := Centred45.both G _ (exp_pos _).le
    (fun z => by rw [hg.2.2.2.1,H.log]) spec
  exact High105.pinned F hW hh t S hS y hy
    (High105.typical_quarter (High105.cut_frame F hW hh t S) y hn
      (bilinear_mono hsub hb) (expansion_mono hsub he) hem)

/-- The first exposure and the grid both hold for the actual pinning and bans. -/
theorem typical_cut105 (hg : ready99 d G) (hu : BandSimple103.good G)
    (grid : GridD50.params (log d) price100 (cutoff100 (log d)) N)
    (D : BoundsE50.Bounds G (Fin q) (99/100) (log d) price100
      (limit100 (Fintype.card V) d (log d)) (RangeF50.threshold (log d)) (cutoff100 (log d)) N)
    (F : High105.Frame G (fun _ => (univ : Finset (Fin q))) (log d) (c*log d))
    (hm : width105 c*log d ≤ mean105 d q)
    (hh : (h:ℝ) ≤ (log d)^2)
    (W : Finset V) (x : V) (hc : sparseClosed G.nb h (W.erase x))
    (hw : ((W.erase x).card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (i : G.State (Fin q)) (Y : Finset V) (hY : Y ⊆ G.nb x \ W) :
    High105.typical (Free45.cut G (W.erase x)) (Free45.lists G W x i Y)
      (log d) (c*log d) := by
  have H := hg.2.2.2.2.1
  have hs : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact hg.2.2.2.2.2
  have hF := High105.cut_frame F hc hh i Y
  have hb : Centred45.residual G (exp (log d)) := by
    rw [H.log]
    exact hg.1.2.2.2.2
  have hw' : (W.erase x).card ≤ limit100 (Fintype.card V) d (log d) := Nat.le_floor hw
  have ht := transfer104_fixed D hu hw' (hY.trans sdiff_subset)
    (PinnedE50.ordinary G W x i Y hY)
  have hg' := grid100_wide hu (D.order.trans D.palette) D.grid W x i Y hY hw'
  refine High105.reciprocal_unmarked105 hF (Column50.induced G (W.erase x)) hb hs
    (by unfold price100; positivity) ?_ x (High105.ordinary_input hF hs grid hg' ht)
  rw [Fintype.card_fin,H.log]
  unfold width105 mean105 at hm
  linarith only [hm]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.cut_typical105
#print axioms PaperB.Redraw93.typical_cut105
