module
public import ListRoot106
public import ListRate106

@[expose] public section

/-! The only blocks used by the direct test are the first neighbourhood
and the independent set U at a centre. The threshold for single-site
variances is K and the entropy denominator still uses ℓ. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Shape45 Cutoff45
open Spectral45 Stationary45 Redraw48
namespace HighListLocal106
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ} (H : High105.Frame G L ℓ K) (x : V)

open Graph48 (localSum rate)

lemma block_le (F : LState G L → ℝ) (z : V) (a : HighListCentre106.Index V)
    (hl : 0 < ℓ) :
    condEnt (High105.centreDraw G L K x z a) F / Terminal48.b ℓ ≤
      rate (Fintype.card C) ℓ * localSum L K F (U G z z x) := by
  rw [rate, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Local48.independent L (lim K) F _ (U_indep G z z x))
    (Terminal48.b_pos hl).le

def centres (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ) :=
  2 * ∑ z, ∑ a, HighListCentre106.coef H x z a *
    (if z ∈ N then W z * (exp (-Terminal48.b ℓ) / Terminal48.b ℓ * normSq F +
        rate (Fintype.card C) ℓ * localSum L K F (U G z z x))
     else change (High105.centreDraw G L K x z a)
        (tag (HighListCentre106.J G L ℓ K x) (HighListCentre106.ev H x z a) (HighListCentre106.m H x z)) F)

lemma centres_le (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ)
    (hW : ∀ z ∈ N, 0 ≤ W z) :
    HighListCentre106.error H x F N W ≤ centres H x F N W := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left ?_ (HighListCentre106.nn_coef H x z a)) (by norm_num)
  by_cases h : z ∈ N
  · simp only [h, ite_true]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (block_le x F z a H.pos)) (hW z h)
  · simp only [h, ite_false]
    exact le_rfl

/-- Deterministic graph theorem. F and the selection of centres may be
chosen after fixing the graph and the lists. The empirical contribution
and the endpoint discrepancy remain on the right. -/
theorem weighted (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ)
    (hW : ∀ z ∈ N, 0 ≤ W z)
    (henv : ∀ z ∈ N, ∀ s, HighListCentre106.J G L ℓ K x s → HighListCentre106.m H x z s ≤ W z) :
    part F (fun s => Frame45.short L K s x) ≤
      part F (High105.exceptional G L ℓ K) + (1/32) * normSq F +
      2 * localSum L K F (S G x x x) + centres H x F N W := by
  exact (HighListSweep106.weighted H x hn hb he F N W hW henv).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Product48.both L (lim K) F _ (S_indep G x x x)).2 (by norm_num)))
      (centres_le H x F N W hW))

end HighListLocal106
end

/-! Construct the deterministic local envelope, with an explicit row
bound valid at every radius. The parameter choices 12 and 32 are allowed. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Spectral45 Stationary45
open Boundary44 Locality45 Redraw48
namespace HighListNear106
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V]

open Near48 (W D ball nn)

variable {C : Type*} [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} (H : High105.Frame G L ℓ K) (x : V)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))

include hn hb he

theorem envelope (r : ℕ) (z : V) (s : LState G L) (hs : HighListCentre106.J G L ℓ K x s) :
    HighListCentre106.m H x z s ≤ W G ℓ r x z := by
  have hM : ∀ u v, 0 ≤ High105.kernel G L ℓ K s u v :=
    Lw_nonneg G.nb _ (Nat.cast_nonneg _) (by positivity)
  exact Series48.bound hM (compare H.min s) (HighListCentre106.res H hn hb he s hs.1)
    (Rate48.nn ℓ) (Rate48.half H.min hn) (HighListRate106.contract H hn hb s hs.1) _ x z

/-- The previous weighted graph reduction, now with a specific choice of
the deterministic ball and weights, requiring no envelope hypothesis. -/
theorem weighted (F : LState G L → ℝ) (r : ℕ) :
    part F (fun s => Frame45.short L K s x) ≤
      part F (High105.exceptional G L ℓ K) + (1/32) * normSq F +
      2 * Graph48.localSum L K F (Shape45.S G x x x) +
      HighListLocal106.centres H x F (ball G r x) (W G ℓ r x) :=
  HighListLocal106.weighted H x hn hb he F _ _ (fun z _ => nn G ℓ r x z)
    (fun z _ => envelope H x hn hb he r z)

end HighListNear106
end

#print axioms HighListLocal106.block_le
#print axioms HighListLocal106.weighted
#print axioms HighListNear106.envelope
#print axioms HighListNear106.weighted
