module
public import Mark111
public import Deriv111

@[expose] public section

/-! A second derivative marks two distinct positions in order. After
the first letter is fixed, the remaining event is still exchangeable. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1800000
variable {q d : ℕ}

private def fixHead111 (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d+1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

theorem tail_exchangeable111 (E : (Fin (d+1) → Cell q) → Prop)
    (hE : ∀ z (σ : Equiv.Perm (Fin (d+1))), E (z ∘ σ) ↔ E z)
    (b : Cell q) (z : Fin d → Cell q) (σ : Equiv.Perm (Fin d)) :
    E (Fin.cons b (z ∘ σ)) ↔ E (Fin.cons b z) := by
  have h : Fin.cons b (z ∘ σ) = Fin.cons b z ∘ fixHead111 σ := by
    funext i
    cases i using Fin.cases <;> simp [fixHead111]
  rw [h]
  exact hE _ _

theorem second_exchangeable111 (E : (Fin (d+2) → Cell q) → Prop)
    (hE : ∀ z (σ : Equiv.Perm (Fin (d+2))), E (z ∘ σ) ↔ E z)
    (t : Cell q → ℝ) (u : ℝ) :
    HasDerivAt (fun v => marked111 E t v)
      (((d:ℝ)+2)*((d:ℝ)+1) * ∑ b, ∑ c, change111 t b * change111 t c *
        chance (d:=d) (fun z => E (Fin.cons b (Fin.cons c z))) (mix111 t u)) u := by
  let A (b : Cell q) (v : ℝ) := change111 t b *
    chance (d:=d+1) (fun z => E (Fin.cons b z)) (mix111 t v)
  let B (b : Cell q) := ∑ c, change111 t b * change111 t c *
    chance (d:=d) (fun z => E (Fin.cons b (Fin.cons c z))) (mix111 t u)
  have hd (b : Cell q) : HasDerivAt (A b) (((d:ℝ)+1)*B b) u := by
    have h := (marked_deriv111 (d:=d+1) (fun z => E (Fin.cons b z)) t u).const_mul (change111 t b)
    rw [delete_exchangeable111 _ (tail_exchangeable111 E hE b),mul_left_comm] at h
    simpa only [B,A,mul_sum,mul_assoc] using h
  have hs : HasDerivAt (fun v => ∑ b, A b v) (∑ b, ((d:ℝ)+1)*B b) u :=
    HasDerivAt.fun_sum (A:=A) (fun b _ => hd b)
  have he (v : ℝ) : marked111 E t v = ((d:ℝ)+2) * ∑ b, A b v := by
    rw [delete_exchangeable111 E hE,Nat.cast_succ,show (d:ℝ)+1+1 = (d:ℝ)+2 by ring]
  simp_rw [he]
  rw [mul_assoc]
  rw [←mul_sum] at hs
  exact hs.const_mul _

theorem second_mark111 (a : Cell q) (t : Cell q → ℝ) (u : ℝ) :
    HasDerivAt (fun v => marked111 (d:=d+2) (valid a) t v)
      (((d:ℝ)+2)*((d:ℝ)+1) * ∑ b, ∑ c, change111 t b * change111 t c *
        chance (d:=d) (fun z => valid a (Fin.cons b (Fin.cons c z))) (mix111 t u)) u :=
  second_exchangeable111 (valid a) (valid_positions111 a) t u

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tail_exchangeable111
#print axioms PaperB.Overlap107.second_exchangeable111
#print axioms PaperB.Overlap107.second_mark111
