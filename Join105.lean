module
public import Lists105
public import Marginal105
public import Quarter105

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Rare44 Independent44 Clear97 EnsembleY50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] {G : Network V} {d q m k N : ℕ}
    {ℓ K p : ℝ} {W Y U : Finset V} {x : V}

open Flags.Secant.Adaptive Spectral45

/-- A fixed scale multiplier is sufficient for all degrees. Keep it
as an argument so the later signed estimate can choose its size. -/
def width105 (c : ℝ) := 100*c*exp (4*(6*price100+1))

theorem width_le105 {c : ℝ} (hc : 10000 ≤ c) : 100*c ≤ width105 c := by
  have hp : 0 < price100 := exp_pos _
  have h := show 0 < c by linarith only [hc]
  exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

theorem width_pos105 {c : ℝ} (hc : 10000 ≤ c) : 1 ≤ width105 c := by
  linarith only [hc,width_le105 hc]

variable {c : ℝ} {h : ℕ}
private theorem empty105 (D : Type*) [Fintype D] :
    (( (univ : Finset D) \ univ).card:ℝ) = 0 := by simp

theorem frame105 (hg : ready99 d G) (hu : BandSimple103.good G)
    (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (hc : 10000 ≤ c) (hm : width105 c * log d ≤ mean105 d q) :
    High105.Frame G (fun _ => (univ : Finset (Fin q))) (log d) (c*log d) := by
  have H := hq.data
  refine ⟨H.min,mul_le_mul_of_nonneg_right hc H.hℓ.le,by rw [Fintype.card_fin]; exact hq.colors,
    ?_,?_,?_,hu,?_⟩
  · rw [H.log,Fintype.card_fin]; exact hq.ratio
  · rw [H.log,Fintype.card_fin,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right (width_le105 hc) H.hℓ.le).trans hm
  · intro x; rw [hg.2.2.2.1,H.log]
  · intro y
    exact (empty105 (Fin q)).le.trans (sq_nonneg _)

theorem bounds105 (E : Inputs104 G d N K)
    (hq : RangeF50.Range (Fintype.card V) d q (log d))
    (hlo : log (d:ℝ)/2 ≤ (d:ℝ)/q) :
    BoundsE50.Bounds G (Fin q) (99/100) (log d) price100 (limit100 (Fintype.card V) d (log d))
      (RangeF50.threshold (log d)) (cutoff100 (log d)) N := by
  have S := fixed_schedule104 hq E.order hlo E.size.start E.size.dyadic E.grid
  exact ⟨S.margin,S.order,S.lower,by rw [Fintype.card_fin];exact S.palette,
    (E.base q hq).2,E.first q hq hlo,E.tests q hq hlo⟩

theorem cut_bounds105 (hg : ready99 d G)
    (F : High105.Frame G (fun _ => (univ : Finset (Fin q))) (log d) (c*log d))
    (hW : sparseClosed G.nb h (W.erase x)) (hh : (h:ℝ) ≤ (log d)^2)
    (t : G.State (Fin q)) (S : Finset V) (hS : S ⊆ G.nb x \ W)
    (y : V) (hy : y ∉ W)
    (hem : High105.empirical (Free45.cut G (W.erase x)) (Free45.lists G W x t S) (log d) (c*log d)) :
    4 * (G.shortList y (G.banned W x t S)).card ≤ (G.banned W x t S).card := by
  have H := hg.2.2.2.2.1
  have spec : Centred45.residual G (exp (log d)) := by rw [H.log]; exact hg.1.2.2.2.2
  have hn : exp (log d)^6 ≤ Fintype.card V := by rw [H.log]; exact hg.2.2.2.2.2
  have hsub := (Column50.induced G (W.erase x)).1
  obtain ⟨hb,he⟩ := Centred45.both G _ (exp_pos _).le
    (fun z => by rw [hg.2.2.2.1,H.log]) spec
  exact High105.pinned F hW hh t S hS y hy
    (High105.quarter (High105.cut_frame F hW hh t S) y hn
      (bilinear_mono hsub hb) (expansion_mono hsub he) hem)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.width_le105
#print axioms PaperB.Redraw93.width_pos105
#print axioms PaperB.Redraw93.frame105
#print axioms PaperB.Redraw93.bounds105
#print axioms PaperB.Redraw93.cut_bounds105
