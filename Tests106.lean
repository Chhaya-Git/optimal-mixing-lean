module
public import Signed106
public import Rate106

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}


open Flags.Secant.Adaptive PaperB.Fibres
variable {κ : ℝ} {h : ℕ} (E : inputs105 G d N κ) (hκ : 10^48 ≤ κ)
    (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (hz : ¬zone104 (Fintype.card V) d q (width105 κ))

include E hκ hq hz

theorem tests106 (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ (log d)^2)
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10)) :
    let ℓ := log (d:ℝ)
    let w := Moment50.weights G U (Fintype.card (Fin q)) ℓ
    feasible G.near U (4*d^2) w ∧
      Fibre.lowTest G.uniform (G.siteLaw (Fin q) (κ*ℓ)) U (G.pin U) w
        (1/10^10) (Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ) ∧
      Fibre.lower G.uniform (G.siteLaw (Fin q) (κ*ℓ)) U (G.pin U) w
        (20*√(exp ℓ)/(κ*ℓ)) := by
  have F := high_frame106 E hκ hq hz
  have spec : Centred45.residual G (exp (log d)) := by
    rw [hq.data.log]; exact E.1.prior.1.1.2.2.2.2
  have hu : 0 < κ*log d := mul_pos (by linarith only [hκ]) hq.data.hℓ
  obtain ⟨hw',hlo⟩ := signed106 E hκ hq hz hc hh hw
  exact ⟨hw',hlo,HighCutoff106.lower F (top106 hq) hc hh (by linarith only [hκ])
    (fun _ g => Cells51.crude (exp_pos _).le spec U hu g)⟩

theorem current106 (hc : sparseClosed G.nb h Uᶜ) (hk : h+4 ≤ RangeF50.threshold (log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (s : G.State (Fin q)) (x : V) (hx : x ∈ U) :
    (1/2:ℝ)^d / Fintype.card (Fin q) ≤
      (((G.fixed Uᶜ s).filter (fun a => a.val x = s.val x)).card:ℝ)/(G.fixed Uᶜ s).card := by
  have hq' : RangeF50.Range (Fintype.card V) d (Fintype.card (Fin q)) (log d) := by
    rw [Fintype.card_fin]
    exact hq
  have ht := High105.marginal E.1.prior.1 hq' (E.1.base q hq).1 hc hk hw s x hx (s.val x)
    (fun y hy _ => s.property x y hy)
    (outside105 E.1 E.2 (by linarith only [hκ]) hq hz hk)
  refine ht.2.trans (le_of_eq ?_)
  congr 3
  ext a
  simp

end PaperB.Redraw93
#print axioms PaperB.Redraw93.tests106
#print axioms PaperB.Redraw93.current106
