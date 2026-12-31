module
public import Axis113

@[expose] public section

/-! A marked row of good marginal mass carries at most 6/q in absolute
perturbation. Charge each large cell for one row and one column. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem change_abs113 (ht : Law t) (b : Cell q) :
    |change111 t b| ≤ t b + product111 t b := by
  have h₁ := ht.nn b
  have h₂ : 0 ≤ product111 t b := mul_nonneg ((lineRow_law ht).nn _) ((col_law111 ht).nn _)
  rw [change111,abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem row_abs113 (ht : Law t) (i : Fin q) :
    (∑ j, |change111 t (i,j)|) ≤ 2 * lineRow t i := by
  refine (sum_le_sum (s:=univ) fun j _ => change_abs113 ht (i,j)).trans_eq ?_
  rw [sum_add_distrib]
  simp only [product111,←mul_sum,(col_law111 ht).total,mul_one,two_mul]
  rfl

theorem col_abs113 (ht : Law t) (j : Fin q) :
    (∑ i, |change111 t (i,j)|) ≤ 2 * lineCol t j := by
  refine (sum_le_sum (s:=univ) fun i _ => change_abs113 ht (i,j)).trans_eq ?_
  rw [sum_add_distrib]
  simp only [product111,←sum_mul,(lineRow_law ht).total,one_mul,two_mul]
  rfl

theorem total_abs113 (ht : Law t) : ∑ b, |change111 t b| ≤ 2 := by
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum (s:=univ) fun i _ => row_abs113 ht i).trans_eq
    (by rw [←mul_sum,(lineRow_law ht).total,mul_one])

def onRow113 (t : Cell q → ℝ) (I : Finset (Fin q)) (b c : Cell q) :=
  if b.1 ∈ I ∧ b.1 = c.1 then |change111 t b| else 0

def onCol113 (t : Cell q → ℝ) (J : Finset (Fin q)) (b c : Cell q) :=
  if b.2 ∈ J ∧ b.2 = c.2 then |change111 t b| else 0

def flaggedCost113 (I J : Finset (Fin q)) (t : Cell q → ℝ) (b : Cell q) :=
  if b.1 ∈ I ∧ b.2 ∈ J ∧ flagged113 t b then |change111 t b| else 0

theorem flagged_cover113 (I J : Finset (Fin q)) (t : Cell q → ℝ) (b : Cell q) :
    flaggedCost113 I J t b ≤ ∑ c ∈ largeCells t, (onRow113 t I b c + onCol113 t J b c) := by
  have hr (c) : 0 ≤ onRow113 t I b c := ite_nonneg (abs_nonneg _) le_rfl
  have hc (c) : 0 ≤ onCol113 t J b c := ite_nonneg (abs_nonneg _) le_rfl
  have hn (c) (_ : c ∈ largeCells t) := add_nonneg (hr c) (hc c)
  rw [flaggedCost113]
  split
  · rename_i h
    rcases h with ⟨hi,hj,⟨k,hk⟩|⟨k,hk⟩⟩
    · refine le_trans ?_ (single_le_sum hn hk)
      rw [onCol113,ite_eq_left (And.intro hj rfl)]
      exact le_add_of_nonneg_left (hr _)
    refine le_trans ?_ (single_le_sum hn hk)
    rw [onRow113,ite_eq_left (And.intro hi rfl)]
    exact le_add_of_nonneg_right (hc _)
  exact sum_nonneg hn

end PaperB.Overlap107
#print axioms PaperB.Overlap107.total_abs113
#print axioms PaperB.Overlap107.flagged_cover113
