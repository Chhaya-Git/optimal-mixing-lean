module
public import RowTest117

@[expose] public section

/-! A uniform radius for the edge and word perturbations. The word sum
costs at most twice the length times the maximum edge perturbation. -/
noncomputable section
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1200000
variable {C : Type} {d M D : ℝ} {N : C → Finset C} {x : C → C → ℝ}

def radius117 (d M : ℝ) := 1/(800*M*d^2)

theorem radius_pos117 (hd : 1 ≤ d) (hM : 0 < M) : 0 < radius117 d M := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  unfold radius117
  positivity

theorem test_max117 (hcard : ∀ i, ((N i).card:ℝ) = D) (hD : 0 < D) (hd : 1 ≤ d)
    {R : ℝ} (hc : ∀ i j, j ∈ N i → |x i j| ≤ R) (a b : C) (hb : b ∈ N a) :
    |test117 N D d x a b| ≤ 2*R := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have h0 : 0 ≤ 1-1/d := sub_nonneg.mpr ((div_le_iff₀ hd').mpr (by simpa using hd))
  have h1 : 1-1/d ≤ 1 := sub_le_self _ (by positivity)
  have ha : |rowMass117 N x a / D| ≤ R := by
    rw [abs_div,abs_of_pos hD]
    refine (div_le_iff₀ hD).mpr ?_
    calc
      |rowMass117 N x a| ≤ ∑ j ∈ N a, |x a j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ N a, R := sum_le_sum fun j hj => hc a j hj
      _ = R*D := by rw [sum_const,nsmul_eq_mul,hcard,mul_comm]
  unfold test117
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg h0,two_mul]
  exact add_le_add (hc a b hb)
    ((mul_le_of_le_one_left (abs_nonneg _) h1).trans ha)

theorem radius_test117 (hcard : ∀ i, ((N i).card:ℝ) = D) (hD : 0 < D)
    (hd : 1 ≤ d) (hM : 0 < M)
    (hc : ∀ i j, j ∈ N i → |x i j| ≤ radius117 d M) :
    (∀ i j, j ∈ N i → |M*x i j| ≤ (1/(100*d))/4) ∧
    (∀ (k : ℕ), (k:ℝ) = d → ∀ (a : C) (z : Fin k → C),
      (∀ i, z i ∈ N a) → |M * ∑ i, test117 N D d x a (z i)| ≤ (1/(100*d))/4) := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have he : M * (d * (2*radius117 d M)) = (1/(100*d))/4 := by
    unfold radius117
    field_simp
    ring
  constructor
  · intro i j hj
    rw [abs_mul,abs_of_pos hM,←he]
    apply mul_le_mul_of_nonneg_left _ hM.le
    exact (hc i j hj).trans ((show radius117 d M ≤ 2*radius117 d M by
      linarith only [radius_pos117 hd hM]).trans
        (le_mul_of_one_le_left (by have := radius_pos117 hd hM; positivity) hd))
  intro k hk a z hz
  rw [abs_mul,abs_of_pos hM,←he]
  apply mul_le_mul_of_nonneg_left _ hM.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, 2*radius117 d M :=
      sum_le_sum fun i _ => test_max117 hcard hD hd hc a (z i) (hz i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,hk]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.radius_pos117
#print axioms PaperB.Overlap107.test_max117
#print axioms PaperB.Overlap107.radius_test117
