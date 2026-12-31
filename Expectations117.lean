module
public import Witness117
public import Covariance117
public import WordMean107

@[expose] public section

/-! A linear test on a source and its ordered word. Its expectation
depends only on the directed edge frequencies. Under the reference law
the test has mean zero and its second moment is a multiple of varForm117. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {x : C → ℝ} {P ν : C → (Fin d → C) → ℝ} {u F : C → C → ℝ} {A D M : ℝ}

def score117 (d : ℕ) (M : ℝ) (u : C → C → ℝ) (p : C × (Fin d → C)) :=
  M * ∑ i, u p.1 (p.2 i)

theorem score_mean117 (M : ℝ) (hd : 0 < d)
    (hoff : ∀ a b, b ∉ N a → x a * freq (P a) b = 0)
    (hu : (∑ a, rowMass117 N u a) = 0) :
    (∑ p : C × (Fin d → C), (x p.1 * P p.1 p.2) * score117 d M u p) =
      (d:ℝ)*M*inner117 N u (fun a b => x a * freq (P a) b - 1/M) := by
  have he (a : C) :
      (∑ z, x a * P a z * (M * ∑ i, u a (z i))) =
        (d:ℝ)*M * ∑ b ∈ N a, u a b * (x a * freq (P a) b) := by
    calc
      _ = x a * M * ∑ z, P a z * ∑ i, u a (z i) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [freq_average hd (u a),sum_subset (subset_univ (N a))
          (fun b _ hb => by rw [hoff a b hb,mul_zero])]
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
  have hc : inner117 N u (fun a b => x a * freq (P a) b - 1/M) =
      ∑ a, ∑ b ∈ N a, u a b * (x a * freq (P a) b) := by
    unfold rowMass117 at hu
    simp only [inner117,mul_sub,sum_sub_distrib,←sum_mul,hu,zero_mul,sub_zero]
  rw [Fintype.sum_prod_type,hc,mul_sum]
  exact sum_congr rfl fun a _ => he a

theorem score_zero117 [DecidableEq C] (A M : ℝ)
    (h₁ : ∀ a i b, (∑ z, if z i = b then ν a z else 0) =
      if b ∈ N a then 1/D else 0)
    (hu : (∑ a, rowMass117 N u a) = 0) :
    (∑ p : C × (Fin d → C), (1/A * ν p.1 p.2) * score117 d M u p) = 0 := by
  have he (a : C) : (∑ z, ν a z * ∑ i, u a (z i)) = (d:ℝ) * (rowMass117 N u a / D) := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [slot_one117 _ (h₁ a _) (u a),sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,rowMass117]
  rw [Fintype.sum_prod_type]
  calc
    _ = 1/A * M * ∑ a, ∑ z, ν a z * ∑ i, u a (z i) := by
      simp only [score117,mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp only [he,←mul_sum,←sum_div,hu,zero_div,mul_zero]

theorem score_second117 (hA : 0 < A) (hD : 0 < D) (hM : M = A*D)
    (hsecond : (∑ a, ∑ z, ν a z * (∑ i, u a (z i))^2) =
      (d:ℝ)/D * varForm117 N F d u) :
    (∑ p : C × (Fin d → C), (1/A * ν p.1 p.2) * (score117 d M u p)^2) =
      (d:ℝ)*M * varForm117 N F d u := by
  rw [Fintype.sum_prod_type]
  calc
    _ = (1/A * M^2) * ∑ a, ∑ z, ν a z * (∑ i, u a (z i))^2 := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold score117; ring
    _ = _ := by
      rw [hsecond,hM]
      field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.score_mean117
#print axioms PaperB.Overlap107.score_zero117
#print axioms PaperB.Overlap107.score_second117
