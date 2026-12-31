module
public import Conditional105
public import Marginal104
public import Connect104

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

open Flags.Secant.Adaptive Spectral45


variable {h : ℕ} {c : ℝ}

theorem width_log105 (E : Size104 d K) : K ≤ log d := by
  have hb : 1 ≤ WideFrame99.B := by
    unfold WideFrame99.B
    linarith only [one_le_exp (by norm_num : (0:ℝ) ≤ 400)]
  have h : K ≤ 3*WideFrame99.B*K := le_mul_of_one_le_left (by linarith [E.lower])
    (by linarith only [hb])
  have hx := le_self_pow₀ (E.lower.trans h) (by decide : 2 ≠ 0)
  linarith only [h,hx,E.lower,E.localBound]

/-- The only high-mean dichotomy needed later is between a load supporting
the grid and a mean supporting pointwise counting. -/
theorem off105 (E : Size104 d (width105 c)) (hc : 10000 ≤ c)
    (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (hz : ¬zone104 (Fintype.card V) d q (width105 c)) :
    width105 c * log d ≤ mean105 d q ∧ c*log d ≤ (log d)^4 := by
  have hk := width_log105 E
  have H := hq.data
  constructor
  · rcases le_total (log (d:ℝ)/2) ((d:ℝ)/q) with hlo|hhi
    · exact le_of_not_gt (fun he => hz ⟨hq,hlo,he.le⟩)
    refine le_trans (mul_le_mul_of_nonneg_right hk H.hℓ.le) ?_
    rw [←sq]
    exact (pow_le_pow_right₀ (by linarith only [H.hl]) (by decide : 2 ≤ 20)).trans (large105 hq hhi)
  rw [show (4:ℕ) = 3+1 by decide,pow_succ]
  exact mul_le_mul_of_nonneg_right ((show c ≤ log d by linarith only [width_le105 hc,hc,hk]).trans
    (le_self_pow₀ (by linarith only [H.hl]) (by decide))) H.hℓ.le

theorem outside105 (E : Inputs104 G d N (width105 c)) (hg : long105 d G)
    (hc : 10000 ≤ c) (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (hz : ¬zone104 (Fintype.card V) d q (width105 c))
    (hk : h+4 ≤ RangeF50.threshold (log d))
    (W : Finset V) (x : V) (hW : sparseClosed G.nb h (W.erase x))
    (hw : ((W.erase x).card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(log d)^10))
    (t : G.State (Fin q)) (S : Finset V) (hS : S ⊆ G.nb x \ W) (y : V) (hy : y ∉ W) :
    4 * (G.shortList y (G.banned W x t S)).card ≤ (G.banned W x t S).card := by
  have hh : (h:ℝ) ≤ (log d)^2 :=
    (threshold99 E.size.large.min hk).trans (le_self_pow₀ (by linarith only [hq.data.hl]) (by decide))
  obtain ⟨hm,hb⟩ := off105 E.size hc hq hz
  have F := frame105 E.prior.1 E.prior.2.1 hq hc hm
  rcases le_total (log (d:ℝ)/2) ((d:ℝ)/q) with hlo|hhi
  · exact cut_typical105 E.prior.1 F hW hh t S hS y hy
      (typical_cut105 E.prior.1 E.prior.2.1 E.grid (bounds105 E hq hlo) F hm hh W x hW hw t S hS)
  exact cut_bounds105 E.prior.1 F hW hh t S hS y hy
    (ordinary_short105 hg ⟨hq,large105 hq hhi⟩ hb W x t S hS)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.width_log105
#print axioms PaperB.Redraw93.off105
#print axioms PaperB.Redraw93.outside105
