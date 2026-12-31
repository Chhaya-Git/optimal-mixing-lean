module
public import Pattern111

@[expose] public section

/-! Signed derivatives in terms of the exact missing-set probabilities. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {t : Cell q → ℝ}

theorem first_pattern111 (ht : Law t) (I J : Finset (Fin q)) (s : Cell q → ℝ) :
    (∑ b, change111 t b * chance (d:=d) (fun z => cover111 I J (Fin.cons b z)) s) =
      ∑ b, change111 t b * chance (d:=d) (pattern111 I J {b.1} {b.2}) s :=
  contract111 s _ _ _ _ (first_flag111 ht I J)

theorem second_pattern111 (ht : Law t) (I J : Finset (Fin q)) (s : Cell q → ℝ)
    (b : Cell q) :
    (∑ c, change111 t c * chance (d:=d) (fun z => pattern111 I J {b.1} {b.2} (Fin.cons c z)) s) =
      ∑ c, (change111 t c * pairSign111 b c) *
        chance (d:=d) (pattern111 I J {b.1,c.1} {b.2,c.2}) s := by
  refine contract111 s _ _ _ _ fun z => ?_
  simp only [mul_assoc]
  exact second_flag111 ht I J b z

theorem slope_pattern111 (ht : Law t) (I J : Finset (Fin q)) (u : ℝ) :
    marked111 (d:=d+1) (cover111 I J) t u = ((d:ℝ)+1) * ∑ b, change111 t b *
      chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) := by
  rw [delete_cover111,first_pattern111 ht]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.first_pattern111
#print axioms PaperB.Overlap107.second_pattern111
#print axioms PaperB.Overlap107.slope_pattern111
