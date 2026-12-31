module
public import Feasible49

@[expose] public section

/-! The move-weighted form of the list estimate. Both the empirical
error and the move derivative are explicit sums. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49
open Spectral45 Rates49 Redraw48 Feasible49 Flags.Secant.Adaptive
namespace Graph49
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {x y : V} {i : ↥(L x)}

def shortMass (u ℓ : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (field (x:=x) (i:=i) u f)
    (fun s => Frame45.short (mark G L x i) ℓ s x)

def empirical (u ℓ : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (field (x:=x) (i:=i) u f)
    (Stationary45.many G (mark G L x i) ℓ)

def diagonal (u : ℝ) (f : LState G L → ℝ) :=
  ∑ s, ∑ x, ∑ t ∈ choices x s, ((act L s x).card : ℝ) * rate u x s *
    (rate u x s * (f t - f s)^2)

def loss (κ ℓ : ℝ) := 1/32 + Weights49.noise ℓ + Distant49.penalty ℓ κ

lemma energy_nn (u : ℝ) (f : LState G L → ℝ) : 0 ≤ energy u f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (nn _ _ _) (sq_nonneg _)

theorem long (hl : 0 < ℓ) (hκ : 1 ≤ κ) (f : LState G L → ℝ) :
    energy (κ*ℓ) f ≤ shortMass (κ*ℓ) ℓ f + 4 * κ * diagonal (κ*ℓ) f := by
  let u := κ*ℓ
  have eq : diagonal u f =
      ∑ x, ∑ i : ↥(L x), ∑ s : Env G L x i, ((act L (src s) x).card : ℝ) *
        rate u x (src s) * field u f s ^ 2 := by
    rw [diagonal, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [field_sq]
    exact (moves x (fun s t => ((act L s x).card : ℝ) * rate u x s *
      (rate u x s * (f t - f s)^2))).symm
  rw [← total, shortMass, eq]
  simp only [part, normSq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun s _ => ?_
  let a := ((act L (src s) x).card : ℝ)
  have ha : 0 < a := size _ _
  have hk : 0 ≤ κ := by linarith
  by_cases hs : Frame45.short (mark G L x i) ℓ s x
  · rw [Rare44.ind_pos hs, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg ha.le (nn _ _ _)) (sq_nonneg _)))
  rw [Rare44.ind_neg hs, mul_zero, zero_add, ← mul_assoc]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  unfold Frame45.short at hs
  rw [here] at hs
  change ¬ a ≤ 30 / 100 * ℓ at hs
  change 1 ≤ 4 * κ * (a * (1 / max (κ * ℓ) a))
  rw [← mul_div_assoc, ← mul_div_assoc, one_le_div (ha.trans_le (le_max_right _ _))]
  exact max_le (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hs) hk, mul_nonneg hk hl.le])
    (by linarith only [mul_le_mul_of_nonneg_right hκ ha.le,ha])

variable (H : Frame G L ℓ K)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hsub : ∀ y, G.nb y ⊆ A.nb y)
    (hc : Weights49.cap (Fintype.card C) ℓ ≤ 1)
    (hκ : 1 ≤ κ)
include H hn hb he hban hsub hc hκ

theorem fixed (f : LState G L → ℝ) (x : V) (i : ↥(L x)) :
    let F := field (x:=x) (i:=i) (κ*ℓ) f
    let M := mark G L x i
    part F (fun s => Frame45.short M ℓ s x) ≤
      part F (Stationary45.many G M ℓ) + (1/32 + Weights49.noise ℓ) * normSq F +
      300 * κ * (∑ y ∈ univ.erase x, weight A G (Fintype.card C) ℓ x y *
        Derivative49.site (κ*ℓ) F y) + Distant49.far (frame H hban x i) x F := by
  intro F M
  let J := frame H hban x i
  have h := Near48.weighted J x hn hb he F 32
  rw [Distant49.parts] at h
  have hc' := Weights49.combine J x F
  have hl := Feasible49.local_bound H hc hsub hκ F
  unfold M
  linarith only [h,hc',hl]

theorem weighted (f : LState G L → ℝ) :
    shortMass (κ*ℓ) ℓ f ≤ empirical (κ*ℓ) ℓ f + loss κ ℓ * energy (κ*ℓ) f +
      300 * κ * Derivative49.form (κ*ℓ) f (weight A G (Fintype.card C) ℓ) := by
  have h := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    fixed H hn hb he hban hsub hc hκ f x i
  simp only [sum_add_distrib, ← mul_sum, total] at h
  have hf := Distant49.aggregate H hn hb he hκ f hban
  unfold shortMass empirical loss Derivative49.form
  linarith only [h,hf]

theorem list (f : LState G L → ℝ) :
    (1 - loss κ ℓ) * energy (κ*ℓ) f ≤
      empirical (κ*ℓ) ℓ f + 4 * κ * diagonal (κ*ℓ) f +
      300 * κ * Derivative49.form (κ*ℓ) f (weight A G (Fintype.card C) ℓ) := by
  linarith only [long H.pos hκ f, weighted H hn hb he hban hsub hc hκ f]

end Graph49
#print axioms Graph49.long
#print axioms Graph49.weighted
#print axioms Graph49.list
