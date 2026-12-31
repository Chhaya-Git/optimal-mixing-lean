module
public import Product68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}

omit [Fintype V] in
lemma predictor (a : V → ℝ) (ha : ∀ y, 0 ≤ a y) (f : Finset V → ℝ) (D : Finset V) :
    ∃ c, Cube.avg a (fun j => (f j-c)^2) D ≤ Cube.D a f D := by
  let c := Cube.avg a f D / Cube.Z a D
  have hz : 0 < Cube.Z a D := lt_of_lt_of_le zero_lt_one (Cube.normalization a ha D)
  have hu : c * Cube.Z a D = Cube.avg a f D := div_mul_cancel₀ _ hz.ne'
  have e : Cube.avg a (fun j => (f j-c)^2) D =
      Cube.avg a (fun j => f j^2) D - 2*c*Cube.avg a f D + c^2 * Cube.Z a D := by
    unfold Cube.Z Cube.avg
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_;ring
  refine ⟨c, (mul_le_mul_iff_right₀ hz).mp ?_⟩
  rw [e]
  refine le_trans (le_of_eq ?_) (Cube.variance a f ha D)
  rw [Cube.var,← hu]
  ring

lemma at_zero (hb : 0 < b) (h : Tree G x) (f : Space i t → ℝ) (s : Space i t) :
    ∃ c, avg (mass b i t) (star x) (absent x (fun j => (f j-c)^2)) s ≤
      avg (mass b i t) (star x) (sum_cost f b (G.nb x)) s := by
  obtain ⟨c,v⟩ := predictor (Star53.act b t) (fun y => (rate_pos hb y t).le)
    (fun U => f (fill (ball G x) s U)) (leaves x s)
  refine ⟨c,?_⟩
  rw [leaves_mean b h,leaves_cost b h]
  exact mul_le_mul_of_nonneg_left v (Next57.positive hb _ _).le
#print axioms at_zero

end Smooth68
