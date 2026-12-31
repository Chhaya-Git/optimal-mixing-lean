module
public import MarkInitial106
public import Main105

@[expose] public section

/-! Marked loss under a sparse pinning. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

open Flags.Secant.Adaptive High105
variable {c : ℝ} {h : ℕ}

section
variable [Fintype C] {L : V → Finset C}

def weighted106 (G : Network V) (L : V → Finset C) (ℓ K : ℝ) :=
  ∀ κ : ℝ, 10000 ≤ κ → κ ≤ ℓ → ∀ (f : LState G L → ℝ) (δ : ℝ),
    δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ →
    Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f →
    ChargeG50.lost (κ*ℓ) f (fun _ _ => coarse105 K ℓ) ≤ 1/256 * Rates49.energy (κ*ℓ) f

theorem direct106 (h : ∀ x i (s : Moves49.Env G L x i), coarse105 K ℓ s) :
    weighted106 G L ℓ K := by
  intro κ _ _ f δ _ _
  have he : ChargeG50.lost (κ*ℓ) f (fun _ _ => coarse105 K ℓ) = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun i _ => sum_eq_zero fun s _ => ?_
    rw [ind_neg (not_not.mpr (h x i s)),mul_zero]
  rw [he]
  exact mul_nonneg (by norm_num) (Graph49.energy_nn _ _)

end

theorem top106 (hq : RangeF50.Range (Fintype.card V) d q (log d)) :
    (Fintype.card (Fin q):ℝ) ≤ 2*exp (log d) := by
  rw [Fintype.card_fin,hq.data.log]
  exact_mod_cast hq.upper

theorem pin_frame106 (F : Frame G (fun _ => (univ : Finset (Fin q))) (log d) K)
    (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ (log d)^2) (σ : G.State (Fin q)) :
    Frame (Pins50.free G U) (Pins50.lists G U σ) (log d) K := by
  have hban := Pins50.bans G U σ hc hh (by linarith only [F.min])
  exact subgraph F (Pins50.sub G U)
    (fun x => le_trans (le_add_of_nonneg_right zero_le_one) (hban x))

theorem pinned106 (E : inputs105 G d N c) (hs : 10000 ≤ c)
    (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (hz : ¬zone104 (Fintype.card V) d q (width105 c))
    (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ (log d)^2)
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (σ : G.State (Fin q)) :
    weighted106 (Pins50.free G U) (Pins50.lists G U σ) (log d) (c*log d) := by
  obtain ⟨hm,hb⟩ := off105 E.1.size hs hq hz
  rcases le_total (log (d:ℝ)/2) ((d:ℝ)/q) with hlo|hhi
  · have hu := E.1.prior.2.1
    have hg := E.1.prior.1
    have hf := pin_frame106 (frame105 hg hu hq hs hm) hc hh σ
    have hban := Pins50.bans G U σ hc hh (by linarith only [hf.min])
    have D := bounds105 E.1 hq hlo
    have hU : Uᶜ.card ≤ limit100 (Fintype.card V) d (log d) := Nat.le_floor hw
    have hgrid := marked_grid100_wide hu (D.order.trans D.palette) D.grid U σ hU
    have hn : exp (log d)^6 ≤ Fintype.card V := by rw [hq.data.log]; exact hq.size
    have hr : Centred45.residual G (exp (log d)) := by rw [hq.data.log]; exact hg.1.2.2.2.2
    intro κ hκ hk f δ hδ he
    refine empirical106 hf (top106 hq) (Column50.induced G Uᶜ) hr hn
      (by unfold price100; positivity) ?_ E.1.grid hgrid (marked104_fixed D hu U σ hU)
      hban hκ hk f hδ he
    rw [Fintype.card_fin,hq.data.log]
    unfold width105 mean105 at hm
    linarith only [hm]
  exact direct106 (marked_short105 E.2 ⟨hq,large105 hq hhi⟩ hb U σ)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.direct106
#print axioms PaperB.Redraw93.top106
#print axioms PaperB.Redraw93.pin_frame106
#print axioms PaperB.Redraw93.pinned106
