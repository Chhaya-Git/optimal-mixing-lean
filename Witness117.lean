module
public import Scalar117
public import Tensor117

@[expose] public section

/-! A quantitative test for the quadratic maximum, proved directly on
the symmetric space by subtracting a multiple of each row average.
This form only uses quadratic functionals, without a matrix inverse. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {N : C → Finset C}
  {D d t κ : ℝ} {x : C → C → ℝ} {F : C → C → ℝ}

def slotForm117 (N : C → Finset C) (F u : C → C → ℝ) :=
  ∑ i, ∑ j ∈ N i, ∑ k ∈ N i, u i j * u i k * F j k

def varForm117 (N : C → Finset C) (F : C → C → ℝ) (d : ℝ) (u : C → C → ℝ) :=
  normSq117 N u + (d-1)*slotForm117 N F u

def witness117 (N : C → Finset C) (F : C → C → ℝ) (D d : ℝ) (x : C → C → ℝ) :=
  let u := test117 N D d x
  (1/2 + 1/(4*d))*normSq117 N x ≤ 2*inner117 N u x - varForm117 N F d u

theorem witness_of117 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hcard : ∀ i, ((N i).card:ℝ) = D) (hD : 0 < D)
    (hd : 1 ≤ d) (ht : d*|t| ≤ 3/100) (hk : 0 ≤ κ) (hdk : d*κ ≤ D/10)
    (hx : ∀ i j, x i j = x j i)
    (hcross : (∑ i, ∑ j ∈ N i, rowMass117 N x i * rowMass117 N x j) ≤
      κ * ∑ i, (rowMass117 N x i)^2)
    (hF : ∀ i (f : C → ℝ),
      (∑ j ∈ N i, ∑ k ∈ N i, f j * f k * F j k) ≤
        t^2 * (∑ j ∈ N i, (f j)^2) + (1-t)^2 * ((∑ j ∈ N i, f j)^2 / D)) :
    witness117 N F D d x := by
  have he : 0 ≤ normSq117 N x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ constantSq117 N D x :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hD.le
  have hr : 2*d*constantSq117 N D x ≤ (d+1/10)*normSq117 N x := by
    rw [constantSq117,←mul_div_assoc,div_le_iff₀ hD]
    have hu := row_square117 hs hcard hD hx hk hcross
    linarith only [mul_le_mul_of_nonneg_left hu (by linarith only [hd] : 0 ≤ d),
      mul_le_mul_of_nonneg_right hdk he]
  let u := test117 N D d x
  have hf : slotForm117 N F u ≤
      t^2*normSq117 N u + (1-t)^2*(constantSq117 N D x / d^2) := by
    rw [←test_constant117 hcard hD hd x]
    have ha := sum_le_sum (s:=univ) fun i _ => hF i (u i)
    rw [sum_add_distrib,←mul_sum,←mul_sum,←sum_div] at ha
    exact ha
  unfold witness117
  dsimp only
  rw [test_inner117 hcard hD hd x]
  exact scalar_test117 hd ht he hb hr (test_norm117 hcard hD hd x) hf

end PaperB.Overlap107
#print axioms PaperB.Overlap107.witness_of117
