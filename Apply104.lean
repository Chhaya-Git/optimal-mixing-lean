module
public import SignScale104
public import Target104
public import GrowSignApply102v103

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 Explicit72 Flags.Secant.Adaptive
set_option maxHeartbeats 2600000
variable {V : Type*} [Fintype V] {G : Network V} {d q N : ℕ} {K : ℝ}

/-- Deterministic implication for a palette anywhere in the bounded
     window, using the same pinning schedule as the transition result. -/
theorem fast104 [Nonempty (Fin q)] (E : Inputs104 G d N K)
    (hq : zone104 (Fintype.card V) d q K) (hlog : 100000 ≤ log (log d)) :
    G.fast103 (Fin q) d (log d) := by
  have H := hq.1.data
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have hg := E.prior
  have F := full104 E hq
  have D := bounds104 E hq
  have spec : Centred45.residual G (exp (log d)) := by rw [H.log]; exact hg.1.1.2.2.2.2
  have hn : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact hg.1.2.2.2.2.2
  have hcol := exists104 hg.1 hq.1
  let _ : Nonempty (G.State (Fin q)) := hcol
  let J := Steps103.steps (Fintype.card V) d (log d)
  let m := 4*d^2
  let h := 2*ChoicesM50.threshold (log d)
  have hd : 0 < d := Nat.cast_pos.mp H.hd
  have hℓ := H.hℓ
  have hm : 0 < m := by unfold m; positivity
  have hj : 0 < J := by unfold J Steps103.steps; omega
  obtain ⟨hh,hk⟩ := sign_threshold102_wide H hlog
  have hℓ₁ : 1 ≤ log (d:ℝ) := by linarith only [H.min]
  have hhh : (h:ℝ) ≤ (log d)^2 :=
    (threshold99 H.min hk).trans (le_self_pow₀ hℓ₁ (by decide))
  obtain ⟨hb,hfloor,hscale⟩ := sign_scale104 hq
  have hw (U : Finset V) (hsz : U.card ≤ 2*m*(J-1)) :
      (U.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10) :=
    (Nat.cast_le.mpr hsz).trans (Steps103.pins H)
  have hlogq : 0 ≤ log (q:ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ q from hq.1.colors))
  refine ⟨hcol,coef (Fintype.card V) q d (log d) J,?_,coef104 hq,?_⟩
  · unfold coef Allowance50.cutoff
    positivity
  have hkey := G.band_moments102_wide (C:=Fin q) (κ:=10000) (α:=1/100)
    (δ:=Allowance50.cutoff (Fintype.card V) (exp (log d)) (log d)) (c:=1/10^10)
    (show 1 < Fintype.card (Fin q) by rw [Fintype.card_fin]; exact hq.1.many)
    hj hm hh hb (by norm_num) (by unfold Allowance50.cutoff; positivity)
    F H.log hn hhh hg.1.2.2.2.1 spec
    (Density103.transfer E.sparse (Steps103.budget H) le_rfl)
    (by rw [Fintype.card_fin]; exact hscale) (by rw [Fintype.card_fin]; exact hfloor)
    (fun W _ sz x _ hc i S hS =>
      empirical104 hg.1 hg.2.1 E.grid D F E.size.coarse (joint104 E hq) hhh W x hc (hw _ (card_erase_le.trans sz)) i S hS)
    (fun U hc sz => connect104 hg.1 hq.1 (E.base q hq.1).1 hc hk (hw Uᶜ sz))
    (le_refl _) (by linarith only [H.min,le_self_pow₀ hℓ₁ (by decide : 4 ≠ 0)])
    (by norm_num) (by norm_num)
    (by unfold m; rw [H.log]; push_cast; exact le_rfl)
    (fun U hc sz σ f => target104 hg.1 hg.2.1 hg.2.2.2.2 E.grid D F
      (joint104 E hq) hc hhh (hw Uᶜ sz) σ E.size.giant E.extra f)
  simpa only [coef,H.log,Fintype.card_fin] using hkey


end PaperB.Redraw93
#print axioms PaperB.Redraw93.fast104
