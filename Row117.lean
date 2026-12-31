module
public import RootBound116

@[expose] public section

/-! A symmetric edge table controls its vector of row sums. Completing
a square over the oriented edges avoids dividing by a row norm. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {C : Type} [Fintype C]

def rowMass117 (N : C → Finset C) (x : C → C → ℝ) (i : C) :=
  ∑ j ∈ N i, x i j

def normSq117 (N : C → Finset C) (x : C → C → ℝ) :=
  ∑ i, ∑ j ∈ N i, (x i j)^2

variable {N : C → Finset C} {x : C → C → ℝ} {D κ : ℝ}

theorem row_reverse117 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (f : C → C → ℝ) :
    (∑ i, ∑ j ∈ N i, f j i) = ∑ i, ∑ j ∈ N i, f i j := by
  have he (i : C) (g : C → ℝ) : ∑ j ∈ N i, g j = ∑ j, if j ∈ N i then g j else 0 := by
    rw [←sum_filter,show univ.filter (fun j => j ∈ N i) = N i by ext; simp]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ N i
  · rw [ite_eq_left ((hs i j).mp h),ite_eq_left h]
  rw [ite_eq_right (mt (hs i j).mpr h),ite_eq_right h]

theorem row_square117 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hcard : ∀ i, ((N i).card:ℝ) = D) (hd : 0 < D)
    (hx : ∀ i j, x i j = x j i) (hk : 0 ≤ κ)
    (hcross : (∑ i, ∑ j ∈ N i, rowMass117 N x i * rowMass117 N x j) ≤
      κ * ∑ i, (rowMass117 N x i)^2) :
    2 * (∑ i, (rowMass117 N x i)^2) ≤ (D+κ) * normSq117 N x := by
  let r := rowMass117 N x
  let a := D+κ
  have hrow : (∑ i, ∑ j ∈ N i, r i*x i j) = ∑ i, (r i)^2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [←mul_sum,sq]
    rfl
  have hcol : (∑ i, ∑ j ∈ N i, r j*x i j) = ∑ i, (r i)^2 := by
    refine Eq.trans ?_ ((row_reverse117 hs (fun i j => r i*x i j)).trans hrow)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hx i j]
  have hdrow : (∑ i, ∑ _j ∈ N i, (r i)^2) = D * ∑ i, (r i)^2 := by
    simp only [sum_const,nsmul_eq_mul,hcard,mul_sum]
  have hdcol : (∑ i, ∑ j ∈ N i, (r j)^2) = D * ∑ i, (r i)^2 :=
    (row_reverse117 hs (fun i _ => (r i)^2)).trans hdrow
  have hn : 0 ≤ ∑ i, ∑ j ∈ N i, (a*x i j-r i-r j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have he (i j : C) : (a*x i j-r i-r j)^2 =
      a^2*(x i j)^2 - 2*a*(r i*x i j) - 2*a*(r j*x i j) +
      (r i)^2 + (r j)^2 + 2*(r i*r j) := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,←mul_sum] at hn hrow hcross
  rw [hrow,hcol,hdrow,hdcol] at hn
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hd hk)
  unfold normSq117
  unfold a r at hn
  linarith only [hn,hcross]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.row_reverse117
#print axioms PaperB.Overlap107.row_square117
