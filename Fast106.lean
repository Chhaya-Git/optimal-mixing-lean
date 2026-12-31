module
public import Tests106
public import CoefRate106

@[expose] public section

/-! The full application for an off-band palette with unbounded mean.
The coefficient uses the actual cutoff in the lower estimate.
The heat bath is independent of the auxiliary cutoff. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 3500000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}


open Flags.Secant.Adaptive PaperB.Fibres
variable {κ : ℝ} {h : ℕ} (E : inputs105 G d N κ) (hκ : 10^48 ≤ κ)
    (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (hz : ¬zone104 (Fintype.card V) d q (width105 κ))

include E hκ hq hz

theorem fast106 [Nonempty (Fin q)] (hlog : 100000 ≤ log (log d)) :
    G.fast103 (Fin q) d (log d) := by
  have H := hq.data
  let _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp H.hn)
  have hg := E.1.prior
  have hcol := exists104 hg.1 hq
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
  obtain ⟨hb,hfloor,hscale⟩ := sign_scale106 hq
  have hw (U : Finset V) (hsz : U.card ≤ 2*m*(J-1)) :
      (U.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10) :=
    (Nat.cast_le.mpr hsz).trans (Steps103.pins H)
  have hlogq : 0 ≤ log (q:ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ q from hq.colors))
  let u := κ*log (d:ℝ)
  have hu : 10000*log (d:ℝ) ≤ u := mul_le_mul_of_nonneg_right (by linarith only [hκ]) hℓ.le
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  let B := (Fintype.card V:ℝ)*log q
  let L := (B/J+2)*(1+((20*√(d:ℝ)/u+1/10^10)/Allowance50.cutoff
    (Fintype.card V) d (log d))*J)/(1/10^10)
  refine ⟨hcol,L,?_,rate_coef106 hq hu,?_⟩
  · unfold L B Allowance50.cutoff
    positivity
  have hkey := G.controls106 (C:=Fin q) (u:=u) (δ:=Allowance50.cutoff
      (Fintype.card V) (exp (log d)) (log d)) (c:=1/10^10) (R:=20*√(exp (log d))/u)
    (show 1 < Fintype.card (Fin q) by rw [Fintype.card_fin]; exact hq.many)
    hj hm hh hb (by norm_num) (by unfold Allowance50.cutoff; positivity)
    (Density103.transfer E.1.sparse (Steps103.budget H) le_rfl)
    (by rw [Fintype.card_fin]; exact hscale) (by rw [Fintype.card_fin]; exact hfloor)
    (fun U hc sz s x hx => by
      refine (current106 E hκ hq hz hc hk (hw Uᶜ sz) s x hx).trans (le_of_eq ?_)
      congr 3
      ext a
      simp)
    (fun U hc sz => connect104 hg.1 hq (E.1.base q hq).1 hc hk (hw Uᶜ sz))
    (by positivity) (fun U hc sz => ⟨_,tests106 E hκ hq hz hc hhh (hw Uᶜ sz)⟩)
  simp only [H.log,Fintype.card_fin] at hkey
  simp only [Fintype.card_fin]
  exact hkey

end PaperB.Redraw93
#print axioms PaperB.Redraw93.fast106
