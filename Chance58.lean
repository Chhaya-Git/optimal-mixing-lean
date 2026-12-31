module
public import Distance58

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Raise58
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

open Next57
variable {H : ℝ} {w : Space i t → ℝ}

def Y (N : Network V) (b : ℝ) (x : V) (F : Space i t → V → ℝ) (s : Space i t) :=
  damp (B N b x s) * F s x ^ 2

lemma y_nn (N : Network V) (b : ℝ) (x : V) (F : Space i t → V → ℝ) (s : Space i t) :
    0 ≤ Y N b x F s := mul_nonneg (Rows55.positive _).le (sq_nonneg _)

lemma at_branch (g : regular G N) (hy : y ∈ N.nb x)
    (hb : 0 < b) (hl : Star53.act b t y ≤ 1) (hs : Supported F)
    (s : Space i t) :
    let D := area G x y
    let μ := mass b i t
    prob b x y s * avg μ (ext D) (Y N b x F) s ≤
      4 * avg μ (ext D) (fun r => other x y r * Y N b x F r) s +
      4 * avg μ (ext D) (price F b x D) s := by
  intro D μ
  have y0 : ∀ j : Space i t, ¬ available i t j.val x → Y N b x F j = 0 :=
    fun j e => by simp [Y,hs j _ e]
  have n : 0 ≤ 4 * avg μ (ext D) (fun r => other x y r * Y N b x F r) s +
      4 * avg μ (ext D) (price F b x D) s :=
    add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
      mul_nonneg (nn (pos hb) _ _ _) (mul_nonneg (range _ _ _).1 (y_nn _ _ _ _ _))))
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_nonneg (nn (pos hb) _ _ _)
        (sum_nonneg fun _ _ => gnn hb _ _ _ _)))

  by_cases ey : y ∈ domain t i
  case neg => rw [prob,ite_eq_right ey,zero_mul]; exact n
  by_cases hx : x ∈ domain t i
  case neg =>
    have z : avg μ (ext D) (Y N b x F) s = 0 :=
      sum_eq_zero fun j _ => by rw [y0 j (fun e => hx e.1),mul_zero]
    rw [z,mul_zero]
    exact n
  have h := g.2.1 x y hy
  have v := hit (a:=Star53.act b t) (fun v => (rate_pos hb v t).le) (sites x D s)
    (fun I => F (fill D s I) x) (fun I => B N b x (fill D s I))
    (fun I => other x y (fill D s I)) (full g hy s ey)
    (fun I _ => (range _ _ _).1) (fun I _ => B_nn hb _ _ _) (fun I e => swing g hy e hb hl)
  rw [distance h hx] at v
  dsimp only [μ]
  rw [cube b h hx _ y0,cube b h hx _ (fun r w => by rw [y0 r w,mul_zero]),
    form h hx,prob,ite_eq_left ey,mul_left_comm _ (base _ _ _),
    mul_left_comm (4:ℝ) (base _ _ _),mul_left_comm (4:ℝ) (base _ _ _),←mul_add]
  exact mul_le_mul_of_nonneg_left v (Next57.positive hb D s).le

end Raise58
