module
public import SignHigh106
public import List106
public import Moment106
public import Controls106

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

theorem high_frame106 :
    High105.Frame G (fun _ => (univ : Finset (Fin q))) (log d) (κ*log d) := by
  have hk : 10000 ≤ κ := by linarith only [hκ]
  exact frame105 E.1.prior.1 E.1.prior.2.1 hq hk (off105 E.1.size hk hq hz).1

theorem signed106 (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ (log d)^2)
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10)) :
    let ℓ := log (d:ℝ)
    let w := Moment50.weights G U (Fintype.card (Fin q)) ℓ
    feasible G.near U (4*d^2) w ∧
      Fibre.lowTest G.uniform (G.siteLaw (Fin q) (κ*ℓ)) U (G.pin U) w
        (1/10^10) (Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ) := by
  have H := hq.data
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have hg := E.1.prior.1
  let _ : Nonempty (G.State (Fin q)) := exists104 hg hq
  have spec : Centred45.residual G (exp (log d)) := by
    rw [H.log]; exact hg.1.2.2.2.2
  have hn : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact hg.2.2.2.2.2
  obtain ⟨bil,sq⟩ := Centred45.both G _ (exp_pos _).le (fun x => by rw [hg.2.2.2.1,H.log]) spec
  have hk : 10000 ≤ κ := by linarith only [hκ]
  have hle : κ ≤ log d := by
    linarith only [width_log105 E.1.size,width_le105 hk,hk]
  have F := high_frame106 E hκ hq hz
  refine HighMoment106.test (κ:=κ) (α:=1/100) (c:=1/10^10)
    (m:=4*d^2) HighList106.list F (top106 hq) hn bil sq hh
    (by rw [H.log]; push_cast; exact le_rfl) hk hle
    (by norm_num) (by norm_num) (by norm_num) U hc
    (half_le_self (by unfold Allowance50.cutoff; have hl := H.hℓ; positivity))
    (pinned106 E hk hq hz hc hh hw) ?_
  intro σ f _ _
  have hw' := HighWeights106.nonneg (pin_frame106 F hc hh σ) G
  exact HighSign106.signed (Transport50.pull U σ f) (by linarith only [H.hl]) hκ
    E.1.prior.2.1.2 E.1.prior.2.1.1 hw' E.1.prior.2.2.2.2 E.1.extra.1 E.1.extra.2.1 spec

end PaperB.Redraw93
#print axioms PaperB.Redraw93.high_frame106
#print axioms PaperB.Redraw93.signed106
