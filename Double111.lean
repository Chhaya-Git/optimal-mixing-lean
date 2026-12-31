module
public import Patterns111
public import PairWeight111

@[expose] public section

/-! The four signed patterns of the Hessian. Each ordered pair is
included once. No lower bound on individual cell masses is required. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {t : Cell q → ℝ}

def signedPattern111 (d : ℕ) (I J : Finset (Fin q)) (s : Cell q → ℝ) (b c : Cell q) :=
  pairSign111 b c * chance (d:=d) (pattern111 I J {b.1,c.1} {b.2,c.2}) s

theorem double_pattern111 (ht : Law t) (I J : Finset (Fin q)) (s : Cell q → ℝ) :
    (∑ b, ∑ c, change111 t b * change111 t c *
      chance (d:=d) (fun z => cover111 I J (Fin.cons b (Fin.cons c z))) s) =
    ∑ b, ∑ c, change111 t b * change111 t c * signedPattern111 d I J s b c := by
  calc
    _ = ∑ c, change111 t c * ∑ b, change111 t b *
          chance (d:=d) (fun z => cover111 I J (Fin.cons b (Fin.cons c z))) s := by
        rw [sum_comm]
        simp only [mul_sum,mul_left_comm,mul_assoc]
    _ = ∑ c, change111 t c * ∑ b, change111 t b *
          chance (d:=d) (fun z => pattern111 I J {b.1} {b.2} (Fin.cons c z)) s := by
        refine sum_congr rfl fun c _ => congrArg _ ?_
        exact contract111 s _ _ _ _ (fun z => first_flag111 ht I J (Fin.cons c z))
    _ = ∑ b, change111 t b * ∑ c, change111 t c *
          chance (d:=d) (fun z => pattern111 I J {b.1} {b.2} (Fin.cons c z)) s := by
        simp only [mul_sum]
        rw [sum_comm]
        simp only [mul_left_comm]
    _ = _ := by
        simp only [second_pattern111 ht,mul_sum,mul_assoc,signedPattern111]

def markedCurv111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) (u : ℝ) :=
  ((d:ℝ)+2) * ((d:ℝ)+1) * ∑ b, ∑ c, change111 t b * change111 t c *
    signedPattern111 d I J (mix111 t u) b c

theorem curvature_deriv111 (ht : Law t) (I J : Finset (Fin q)) (u : ℝ) :
    HasDerivAt (fun v => marked111 (d:=d+2) (cover111 I J) t v)
      (markedCurv111 d I J t u) u := by
  have h := second_cover111 (d:=d) I J t u
  rw [double_pattern111 ht I J] at h
  exact h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.double_pattern111
#print axioms PaperB.Overlap107.curvature_deriv111
