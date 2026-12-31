module
public import Target104
public import Paths104
public import GrowSigned102v103

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 Flags.Secant.Adaptive PaperB.Fibres
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V} {d q N : ℕ} {K : ℝ}

/-- One set of admissible weights works for all prescriptions of this pinned set. -/
theorem signed104 (hg : ready99 d G) (hu : BandSimple103.good G)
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
    (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (g : Explicit72.Giant (scale104 K) (log d)) (hx : extra104 G K (log d))
    (α : ℝ) (ha : 0 < α) (hb : α ≤ 1/2000) (U : Finset V)
    (hc : sparseClosed G.nb ⌊α*log d⌋₊ Uᶜ)
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10)) :
    let ℓ := log (d:ℝ)
    let w := Moment50.weights G U q ℓ
    feasible G.near U (4*d^2) w ∧
      Fibre.lowTest G.uniform (G.siteLaw (Fin q) (10000*ℓ)) U (G.pin U) w
        (1/10^10) (Fintype.card V/((d:ℝ)^2*ℓ^13)) := by
  have H := hg.2.2.2.2.1
  let _ : Nonempty (G.State (Fin q)) := exists104 hg hq
  have spec : Centred45.residual G (exp (log d)) := by
    rw [H.log]; exact hg.1.2.2.2.2
  have hn : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact hg.2.2.2.2.2
  obtain ⟨bil,sq⟩ := Centred45.both G _ (exp_pos _).le (fun x => by rw [hg.2.2.2.1,H.log]) spec
  have hh := threshold99 H.min (closed_cutoff99 H.min ha.le hb)
  have he := hh.trans (le_self_pow₀ g.hl (by decide : 2 ≠ 0))
  have hp := WideMoment102.test (κ:=10000) (α:=1/100) (c:=1/10^10)
    (m:=4*d^2) WideMoment102.checked_list F hn bil sq he
    (by rw [H.log]; push_cast; exact le_rfl) (by norm_num)
    (by linarith only [H.min,le_self_pow₀ g.hl (by decide : 4 ≠ 0)])
    (by norm_num) (by norm_num) (by norm_num) U hc
    (fun σ f => target104 hg hu hcut grid D F hj hc he hw σ g hx f)
  simpa only [Fintype.card_fin,Allowance50.cutoff,H.log] using hp


end PaperB.Redraw93
#print axioms PaperB.Redraw93.signed104
