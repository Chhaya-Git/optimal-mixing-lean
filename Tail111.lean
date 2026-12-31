module
public import SmallPair111
public import CurvatureHalf111

@[expose] public section

/-! A finite, explicit analogue of the small-cell Hessian estimate.
The probability comparison after excluding lines is a hypothesis. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {t : Cell q → ℝ} {I J : Finset (Fin q)} {g h R : ℝ}

theorem tailCost_nn111 (q : ℕ) (g h : ℝ) : 0 ≤ tailCost111 q g h :=
  mul_nonneg (exp_pos _).le (sq_nonneg _)

theorem cover_nn111 (ht : Law t) (d : ℕ) (I J : Finset (Fin q)) :
    0 ≤ chance (d:=d) (cover111 I J) t := by
  refine sum_nonneg fun z _ => ?_
  unfold wordWeight
  split
  · exact prod_nonneg fun _ _ => ht.nn _
  exact le_rfl

theorem impossible_pattern111 {A B : Finset (Fin q)} (he : ¬ (A ⊆ I ∧ B ⊆ J)) :
    chance (d:=d) (pattern111 I J A B) t = 0 := by
  apply sum_eq_zero
  intro z _
  refine ite_eq_right fun hz => he ?_
  rw [←hz.1,←hz.2]
  exact ⟨filter_subset _ I,filter_subset _ J⟩

theorem SmallLines111.pattern_bound (H : SmallLines111 d I J t g h) (ht : Law t)
    (hR : 0 ≤ R) (hd : DeletePair111 d I J t R) (b c : Cell q) :
    |signedPattern111 d I J t b c| ≤
      (tailCost111 q g h * (R * chance (d:=d+2) (cover111 I J) t)) * pairWeight111 b c := by
  rw [abs_pattern111 ht,mul_right_comm]
  have hp := mul_nonneg hR (cover_nn111 ht (d+2) I J)
  by_cases he : {b.1,c.1} ⊆ I ∧ {b.2,c.2} ⊆ J
  · obtain ⟨hm,hc⟩ := hd _ _ he.1 he.2 (pairCard111 _ _) (pairCard111 _ _)
    rw [block_cond111 d he.1 he.2 hm]
    exact (mul_le_mul_of_nonneg_left hc (pow_nonneg hm.le _)).trans
      (mul_le_mul_of_nonneg_right (H.prob ht b c he.1 he.2) hp)
  rw [impossible_pattern111 he]
  exact mul_nonneg (mul_nonneg (tailCost_nn111 _ _ _) (pairWeight_nn111 _ _)) hp

def bend111 (d : ℕ) (t : Cell q → ℝ) (g h R : ℝ) :=
  ((d:ℝ)+2) * ((d:ℝ)+1) * 4 * R * tailCost111 q g h * deltaSq t

theorem small_bend111 (ht : Law t) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (H : SmallLines111 d I J (mix111 t u) g h) (hR : 0 ≤ R)
    (hd : DeletePair111 d I J (mix111 t u) R) :
    |markedCurv111 d I J t u| ≤
      bend111 d t g h R * chance (d:=d+2) (cover111 I J) (mix111 t u) := by
  have hm := mix_law111 ht hu
  have hp := mul_nonneg (tailCost_nn111 q g h) (mul_nonneg hR (cover_nn111 hm (d+2) I J))
  have h₂ := pair_form111 t _ hp (H.pattern_bound hm hR hd)
  have h₁ : 0 ≤ ((d:ℝ)+2)*((d:ℝ)+1) := by positivity
  rw [markedCurv111,abs_mul,abs_of_nonneg h₁]
  refine (mul_le_mul_of_nonneg_left h₂ h₁).trans_eq ?_
  unfold bend111
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.impossible_pattern111
#print axioms PaperB.Overlap107.SmallLines111.pattern_bound
#print axioms PaperB.Overlap107.small_bend111
