module
public import Incidence50

@[expose] public section

/-! A coarse estimate for the signed term suffices to control the
total derivative in the empirical argument. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48
open PaperB Independent44 Moves49 Rates49 Moment50
namespace Coarse50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {ℓ K κ d : ℝ}

lemma neighbours (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (u : ℝ)
    (f : LState G L → ℝ) :
    ∑ x, ∑ _y ∈ G.nb x, ∑ s, grad u f x s ^ 2 ≤ d * energy u f := by
  rw [energy,sum_comm (s:=univ) (t:=univ) (f:=fun s x =>
    ∑ t ∈ choices x s, rate u x s * (f t - f s)^2),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_const,nsmul_eq_mul,mul_sum,mul_sum]
  exact sum_le_sum fun s _ => mul_le_mul (hd x) (grad_sq u f s x)
    (sq_nonneg _) ((Nat.cast_nonneg _).trans (hd x))

theorem lower (hd : ∀ v, ((G.nb v).card : ℝ) ≤ d) (u : ℝ)
    (f : LState G L → ℝ) : -(d * energy u f) ≤ conflict u f := by
  have h : (∑ x, ∑ _y ∈ G.nb x, ∑ s, grad u f x s ^ 2) +
      (∑ x, ∑ y ∈ G.nb x, ∑ s, grad u f y s ^ 2) + 2 * conflict u f ≥ 0 := by
    simp only [conflict,mul_sum,← sum_add_distrib]
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun s _ => ?_
    have he : -(grad u f x s * grad u f y s) ≤
        ∑ t ∈ choices x s, ∑ r ∈ choices y s,
          if t.1.val x = r.1.val y then cross u f x y s t r else 0 := by
      unfold grad
      rw [sum_mul, ← sum_neg_distrib]
      simp only [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun t _ => sum_le_sum fun r _ => ?_
      have hx := nn u x s
      have hy := nn u y s
      split_ifs
      · simpa only [cross,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy] using
          neg_abs_le (cross u f x y s t r)
      exact neg_nonpos.mpr (by positivity)
    simp only [← mul_sum]
    linarith only [he,sq_nonneg (grad u f x s - grad u f y s)]
  rw [← Square50.transpose (G:=G) (fun x _ => ∑ s, grad u f x s ^ 2)] at h
  linarith only [h,neighbours hd u f]

theorem full (H : Frame45.Frame G L ℓ K) (hκ : 10000 ≤ κ) (f : LState G L → ℝ) :
    Derivative49.form (κ*ℓ) f (fun _ _ => 1) ≤
      64 * (Forms50.second (κ*ℓ) f + exp ℓ * energy (κ*ℓ) f) := by
  have h := Bound50.square H hκ (Bound50.one G) f
  rw [squareBound,Forms50.full] at h
  linarith only [h,lower H.deg (κ*ℓ) f,diag_nn (κ*ℓ) f]

end Coarse50
#print axioms Coarse50.lower
#print axioms Coarse50.full
