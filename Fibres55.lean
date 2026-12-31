module
public import Two55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

/-! An unnormalised disintegration over the configuration exterior
to a branch. Products depend on the exterior, including the set of
unblocked sites. No division by the mass of an exterior is required. -/

structure Fibres (V : Type*) where
  n : ℕ
  w : Fin n → ℝ
  support : Fin n → Finset V
  rate : Fin n → V → ℝ
  F : Fin n → Finset V → ℝ
  pos : ∀ i, 0 ≤ w i
  act : ∀ i x, 0 ≤ rate i x

namespace Fibres
variable (D : Fibres V)
def birth := ∑ i, D.w i * Cube.D (D.rate i) (D.F i) (D.support i)
def cost := ∑ i, D.w i *
  (Cube.pair (D.rate i) (D.F i) (D.support i) / Cube.Z (D.rate i) (D.support i))
def loss (b : ℝ) := ∑ i, D.w i *
  (Cube.avg (D.rate i) (fun I => (D.F i I)^2) (D.support i) +
    (b + (∑ x ∈ D.support i, D.rate i x)) * (D.F i ∅)^2)
def centred := ∀ i, Cube.avg (D.rate i) (D.F i) (D.support i) = 0

omit [Fintype V] in
lemma nn : 0 ≤ D.birth := sum_nonneg fun i _ =>
  mul_nonneg (D.pos i) (Cube.form_nn _ _ (D.act i) _)

omit [Fintype V] in
lemma copies : D.cost ≤ 2*D.birth := by
  rw [cost,birth,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Cube.bound _ _ (D.act i) _) (D.pos i)

omit [Fintype V] in
lemma residual (hc : D.centred) {b : ℝ} (hb : b ≤ 1) : D.loss b ≤ 6*D.birth := by
  rw [loss,birth,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Cube.branch _ _ (D.act i) _ hb (hc i)) (D.pos i)
end Fibres
end Rows55
