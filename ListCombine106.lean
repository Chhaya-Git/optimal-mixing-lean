module
public import ListRoot106
public import GrowSignWeights102v103

@[expose] public section

/-! The centre redraw uses only the summand indexed by none.
The remaining terms of the old graph weights are nonnegative. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Shape45 Geometry45
open Spectral45 Rates49 Redraw48
namespace HighListCombine106
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} {x y z : V}

open Weights49 (Walk tc cc linear frac cap noise expand)
variable (H : High105.Frame G L ℓ K)
include H

lemma near_bound (x : V) {c : ℝ} (hc : 0 ≤ c) :
    (2 * ∑ z ∈ Near48.ball G 32 x, ∑ a, HighListCentre106.coef H x z a *
      (Near48.W G ℓ 32 x z * c)) ≤
      2 * (Operator49.wrow ℓ 32 * (Centre48.limit ℓ * c)) := by
  have hlim : 0 ≤ Centre48.limit ℓ := by unfold Centre48.limit; positivity
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Near48.row G ℓ H.deg 32 x) (mul_nonneg hlim hc))) (by norm_num)
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul, mul_left_comm (Near48.W _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_right ((HighListCentre106.coef_sum H x z).trans (by
    unfold Centre48.limit; exact le_add_of_nonneg_right (by positivity)))
    (mul_nonneg (Near48.nn _ _ _ _ _) hc)

theorem low (x : V) (g : V → ℝ) (hp : ∀ y, 0 ≤ g y) :
    2 * ∑ z ∈ Near48.ball G 32 x, ∑ a, HighListCentre106.coef H x z a *
      (Near48.W G ℓ 32 x z * (Graph48.rate (Fintype.card C) ℓ * ∑ y ∈ U G z z x, g y)) ≤
        linear G (Fintype.card C) ℓ x g := by
  have hr : 0 ≤ Graph48.rate (Fintype.card C) ℓ :=
    div_nonneg (add_nonneg (Real.log_nonneg (by exact_mod_cast H.hq)) (by norm_num))
      (Terminal48.b_pos H.pos).le
  unfold linear
  refine le_add_of_nonneg_of_le (mul_nonneg hr (sum_nonneg fun i _ =>
    mul_nonneg (WideWeights102.tc_nonneg _ _ _ _) (sum_nonneg fun y _ => hp y))) ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by norm_num)
  rw [← sum_mul]
  have h := mul_le_of_le_one_left (mul_nonneg (Near48.nn G ℓ 32 x z)
    (mul_nonneg hr (sum_nonneg fun y (_ : y ∈ U G z z x) => hp y))) (HighListCentre106.coef_sum H x z)
  refine h.trans ?_
  refine le_trans ?_ (single_le_sum (f := fun a => cc G ℓ x z a *
    (Near48.W G ℓ 32 x z * (Graph48.rate (Fintype.card C) ℓ * ∑ y ∈ Graph48.block G x z a, g y)))
    (fun a _ => mul_nonneg (WideWeights102.cc_nonneg G ℓ x z a) (mul_nonneg (Near48.nn _ _ _ _ _)
      (mul_nonneg hr (sum_nonneg fun y _ => hp y)))) (mem_univ none))
  simp only [cc, one_mul, Graph48.block, le_refl]

theorem combine (x : V) (F : LState G L → ℝ) :
    2 * ∑ z ∈ Near48.ball G 32 x, ∑ a, HighListCentre106.coef H x z a *
      (Near48.W G ℓ 32 x z * (exp (-Terminal48.b ℓ) / Terminal48.b ℓ * normSq F +
        Graph48.rate (Fintype.card C) ℓ * Graph48.localSum L K F (U G z z x))) ≤
    noise ℓ * normSq F + ∑ y, frac G (Fintype.card C) ℓ x y *
        condVar (experiment L {y} (Cutoff45.lim K)) F := by
  have h := near_bound H x (mul_nonneg
    (div_nonneg (exp_pos (-Terminal48.b ℓ)).le (Terminal48.b_pos H.pos).le) (normSq_nn F))
  rw [← expand]
  simp only [Graph48.localSum, mul_add, sum_add_distrib]
  refine add_le_add ?_ (low H x _ (fun y => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg ((experiment _ _ _).nonneg _ _) (sq_nonneg _)))
  simpa only [noise,mul_assoc] using h

end HighListCombine106
end
#print axioms HighListCombine106.low
#print axioms HighListCombine106.combine
