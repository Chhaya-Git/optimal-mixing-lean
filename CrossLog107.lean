module
public import Edges107
public import RowEntropy107

@[expose] public section

/-! Exact cross-entropy from reversibility, followed by the
logarithmic compatibility bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

theorem information (x : Fin q → Fin q → ℝ) :
    entropy (cell x) = 2*log (q:ℝ) - info x := by
  rw [entropy,Fintype.sum_prod_type]
  simp only [cell,info]
  ring

def crossLog (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  ∑ a, cell x a * ∑ b, freq (P a) b * log (ref x a b)

variable (D : Profile x P)
include D

theorem Profile.cross_eq : crossLog x P =
    - entropy (cell x) - ∑ i, ∑ j, x i j * log (avail x i j) := by
  have he (a b : Cell q) :
      cell x a * (freq (P a) b * log (ref x a b)) =
      edgeLaw x P (a,b) * log (cell x b) - edgeLaw x P (a,b) * log (avail x a.1 a.2) := by
    unfold edgeLaw
    rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
    · simp [← ha]
    rcases ((freq_law (D.law a ha) D.len).nn b).eq_or_lt with hb|hb
    · simp [← hb]
    obtain ⟨hc,hx⟩ := D.neighbour ha hb
    rw [ref,ite_eq_left hc,log_div hx.ne' (positive D.bal _ _).ne']
    ring
  unfold crossLog
  simp only [mul_sum,he,sum_sub_distrib]
  rw [D.right_sum (fun b => log (cell x b)),D.left_sum (fun a => log (avail x a.1 a.2))]
  rw [entropy,neg_neg,Fintype.sum_prod_type (f:=fun a => cell x a * log (avail x a.1 a.2))]
  rfl

theorem Profile.cross_bound :
    -crossLog x P - entropy (cell x) - 2*log (1-1/(q:ℝ)) ≤
        log (1 + dev x / ((q:ℝ)-1)^2) := by
  rw [D.cross_eq]
  linarith only [compatibility D.bal]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.information
#print axioms PaperB.Overlap107.Profile.cross_eq
#print axioms PaperB.Overlap107.Profile.cross_bound
