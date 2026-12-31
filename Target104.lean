module
public import Pinned104
public import Extra104
public import GrowTarget102v103

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 Flags.Secant.Adaptive
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V} {d q h N : ℕ}
    {K : ℝ} {U : Finset V}

theorem target104 (hg : ready99 d G) (hu : BandSimple103.good G)
    (hcut : CutsC50.Lower G (log d) 1024)
    (grid : GridD50.params (log d) price100 (cutoff100 (log d)) N)
    (D : BoundsE50.Bounds G (Fin q) (99/100) (log d) price100
      (limit100 (Fintype.card V) d (log d)) (RangeF50.threshold (log d)) (cutoff100 (log d)) N)
    (F : WideFrame99.Frame G (fun _ => (univ : Finset (Fin q))) (log d) K)
    (hj : ∀ {A : Network V} {L : V → Finset (Fin q)},
      Column50.Induced A G → WideFrame99.Frame A L (log d) K →
      WideJoint101.Hyp A G L reciprocal100_wide radius101_wide (log d)
        (ChooseH50.slack (log d) K radius101_wide) (ChooseH50.cap K radius101_wide) K ∧
        Column50.Cut G (Fintype.card (Fin q)) radius101_wide (log d))
    (hc : sparseClosed G.nb h Uᶜ)
    (hh : (h:ℝ) ≤ (log d)^2)
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (σ : G.State (Fin q))
    (g : Explicit72.Giant (scale104 K) (log d)) (hx : extra104 G K (log d)) (f : G.State (Fin q) → ℝ) :
    Moment50.Target G U (log d) 10000 (1/10^10) (1/100)
      (Allowance50.cutoff (Fintype.card V) (exp (log d)) (log d)) σ f := by
  have H := hg.2.2.2.2.1
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have hs : Centred45.residual G (exp (log d)) := by rw [H.log]; exact hg.1.2.2.2.2
  have he := pinned104 hg hu grid D F hj hc hh hw σ
  have e := estimates102_wide he (le_refl 10000) (by linarith only [H.min])
    (by unfold Allowance50.cutoff; positivity) le_rfl f
  have hb := board104 H hg.2.2.2.2.2 g
  have sc := SignExplicit103.inputs hb
    (show cap104 K ≤ (scale104 K) by unfold scale104; linarith only [radius_ge101_wide])
    (cap_ge104 F.hK) (show 2*radius101_wide ≤ (scale104 K) by unfold scale104; linarith only [(cap_ge104 F.hK)]) H.min
  have hd : 10^12 ≤ exp (log d) := by rw [H.log]; linarith only [H.min,H.high]
  have hX : (Fintype.card V:ℝ)/exp (log d) ≤ Fintype.card V/4096 :=
    div_le_div_of_nonneg_left H.hn.le (by norm_num) (by linarith only [hd])
  refine WideSign102.target F hc hh hs radius_ge101_wide le_rfl (by norm_num) hcut hx.1
    hx.2.1 hx.2.2.1 hd ?_ hX hx.2.2.2 hX sc σ f e
  refine hw.trans (div_le_div_of_nonneg_left H.hn.le (exp_pos _) ?_)
  rw [H.log]
  linarith only [le_mul_of_one_le_right H.hd.le (one_le_pow₀ (n:=10) g.hl), H.hd]


end PaperB.Redraw93
#print axioms PaperB.Redraw93.target104
