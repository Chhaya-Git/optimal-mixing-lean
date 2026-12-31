module
public import CountMarginal104
public import GrowEmpirical99v103

@[expose] public section

/-! The pinned one-colour bound in the full off-band range. K enters
only through the ordinary local transfer, not the witness construction. -/
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real Penalty87 Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V C : Type*} {G : Network V} {B : Finset C} {S U : Finset V}
    {d q j p h : ℕ} {ℓ C₀ : ℝ}

variable [Fintype V] [Fintype C]

theorem marginal_of_tails104 {K : ℝ} (hg : ready99 d G)
    (hq : RangeF50.Range (Fintype.card V) d (Fintype.card C) (log d))
    (ha : ActiveZ50.Active G C (log d))
    (F : WideFrame99.Frame G (fun _ => (univ : Finset C)) (log d) K)
    (hc : sparseClosed G.nb h Uᶜ) (hk : h+4 ≤ RangeF50.threshold (log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (s : G.State C) (x : V) (hx : x ∈ U) (i : C)
    (hi : ∀ y ∈ G.nb x, y ∉ U → i ≠ s.val y)
    (ht : tails99_wide G U x C (log d)) :
    0 < ((G.fixed Uᶜ s).card:ℝ) ∧ (1/2:ℝ)^d / Fintype.card C ≤
      (((G.fixed Uᶜ s).filter (fun a => a.val x = i)).card:ℝ) / (G.fixed Uᶜ s).card := by
  refine marginal104 hg hq ha hc hk hw s x hx i hi ?_
  let W := insert x Uᶜ
  intro t _ _ Y hY y hy _
  have H := hg.2.2.2.2.1
  have hs : sparseClosed G.nb h (W.erase x) := by
    rw [show W.erase x = Uᶜ from erase_insert (notMem_compl.mpr hx)]
    exact hc
  have hd := H.hd
  have hh : (h:ℝ) ≤ (log d)^2 :=
    (threshold99 H.min hk).trans (le_self_pow₀ (by linarith only [H.hl]) (by decide))
  have hb := Centred45.both G (exp (log d)) (exp_pos _).le
    (fun v => by rw [hg.2.2.2.1,H.log]) (H.log.symm ▸ hg.1.2.2.2.2)
  have hn : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact hg.2.2.2.2.2
  exact WideStationary99.pinned hn hb.1 hb.2 F
    hh W x hs t Y hY (ht t Y hY) y (mem_sdiff.mp hy).2

end PaperB.Clear97
#print axioms PaperB.Clear97.marginal_of_tails104
