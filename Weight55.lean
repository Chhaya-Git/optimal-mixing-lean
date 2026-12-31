module
public import Redraw55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

variable (a r : V → ℝ) (c : V → Ω → ℝ) (B F : Ω → ℝ)

def fee (A : ∀ v, Refresh μ (c v) B (r v)) := ∑ v, cost (A v) F

lemma all (hB : ∀ i, 0 ≤ B i) (A : ∀ v, Refresh μ (c v) B (r v))
    (ha : ∀ v, 0 ≤ a v) (ha' : ∀ v, a v ≤ L)
    (hm : M = ∑ v, a v * r v) (hv : ∀ i, B i = ∑ v, a v * c v i) :
    M * mean μ (fun i => damp (B i)*F i^2) ≤
      4 * mean μ (fun i => B i * (damp (B i)*F i^2)) + 2 * L * fee r c B F A := by
  have e : mean μ (fun i => B i * (damp (B i)*F i^2)) =
      ∑ v, a v * mean μ (fun i => c v i * (damp (B i)*F i^2)) := by
    unfold mean
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset V))]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => arg 2; arg 1; rw [hv i]
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,hm,sum_mul,fee,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (redraw hB (A v) F) (ha v),
    mul_le_mul_of_nonneg_right (ha' v) (cost_nn (A v) F)]

lemma change (hμ : ∀ i, 0 ≤ μ i) (hB : ∀ i, 0 ≤ B i)
    (A : ∀ v, Refresh μ (c v) B (r v)) (ha : ∀ v, 0 ≤ a v) (ha' : ∀ v, a v ≤ L)
    (hm : M = ∑ v, a v * r v) (hv : ∀ i, B i = ∑ v, a v * c v i)
    {w : ℝ} (hw : 0 ≤ w) (ht : w ≤ 1+M) :
    mean μ (fun i => (1 + M*w*damp (B i))*F i^2) ≤
      1025 * mean μ (fun i => F i^2) + 4*L*w * fee r c B F A := by
  have g := mul_le_mul_of_nonneg_left (all a r c B F hB A ha ha' hm hv) hw
  have j : mean μ (fun i => (4*w) * (B i * (damp (B i)*F i^2))) ≤
      mean μ (fun i => M*w/2 * (damp (B i)*F i^2) + 512 * F i^2) := by
    refine mono hμ fun i => ?_
    linarith only [mul_le_mul_of_nonneg_right (absorb (hB i) hw ht) (sq_nonneg (F i))]
  rw [scalar,Star53.add,scalar,scalar] at j
  simp only [add_mul,one_mul,mul_assoc,Star53.add,scalar] at g j ⊢
  linarith only [g,j]
#print axioms change
end Rows55
