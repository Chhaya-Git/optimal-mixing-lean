module
public import Lines111
public import Subset111

@[expose] public section

/-! Exact coefficients for the first and second derivatives of the
probability of covering arbitrary prescribed row and column sets. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {t : Cell q → ℝ}

theorem first_flag111 (ht : Law t) (I J : Finset (Fin q)) (z : Fin d → Cell q) :
    (∑ b, change111 t b * flag111 (cover111 I J (Fin.cons b z))) =
      ∑ b, change111 t b * flag111 (pattern111 I J {b.1} {b.2} z) := by
  let A := lack111 I (fun i => (z i).1)
  let B := lack111 J (fun i => (z i).2)
  simp only [cover111,needs_lack111,lack_cons111 _ _ _ Prod.fst,
    lack_cons111 _ _ _ Prod.snd,pattern111,flag_and111]
  have h := subtract_axes111 ht (fun i => flag111 (A.erase i = ∅))
    (fun j => flag111 (B.erase j = ∅)) (flag111 (A = ∅)) (flag111 (B = ∅))
  simp only [diff_one111] at h
  exact h

def pairSign111 (b c : Cell q) := sameSign111 b.1 c.1 * sameSign111 b.2 c.2

theorem second_flag111 (ht : Law t) (I J : Finset (Fin q)) (b : Cell q)
    (z : Fin d → Cell q) :
    (∑ c, change111 t c * flag111 (pattern111 I J {b.1} {b.2} (Fin.cons c z))) =
      ∑ c, change111 t c *
        (pairSign111 b c * flag111 (pattern111 I J {b.1,c.1} {b.2,c.2} z)) := by
  let A := lack111 I (fun i => (z i).1)
  let B := lack111 J (fun i => (z i).2)
  simp only [pattern111,flag_and111,lack_cons111 _ _ _ Prod.fst,lack_cons111 _ _ _ Prod.snd]
  have h := subtract_axes111 ht (fun i => flag111 (A.erase i = {b.1}))
    (fun j => flag111 (B.erase j = {b.2})) (flag111 (A = {b.1})) (flag111 (B = {b.2}))
  simp only [diff_two111] at h
  refine h.trans (sum_congr rfl fun c _ => ?_)
  unfold pairSign111 A B
  ring

theorem contract111 (s : Cell q → ℝ) (f g : Cell q → ℝ)
    (E F : Cell q → (Fin d → Cell q) → Prop)
    (h : ∀ z, (∑ b, f b * flag111 (E b z)) = ∑ b, g b * flag111 (F b z)) :
    (∑ b, f b * chance (E b) s) = ∑ b, g b * chance (F b) s := by
  have hw (U : (Fin d → Cell q) → Prop) (z) :
      wordWeight U s z = flag111 (U z) * ∏ i, s (z i) := by
    by_cases he : U z <;> simp [he,wordWeight,flag111]
  simp only [chance,hw,mul_sum,←mul_assoc]
  rw [sum_comm,sum_comm (γ:=Cell q)]
  simp only [←sum_mul,h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.first_flag111
#print axioms PaperB.Overlap107.second_flag111
#print axioms PaperB.Overlap107.contract111
