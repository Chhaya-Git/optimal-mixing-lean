module
public import Cross117
public import Transition116

@[expose] public section

/-! Quadratic forms of one or two independent jumps. Each term
with exactly one matched coordinate is a sum of fibre squares
multiplied by a nonpositive coefficient. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1800000
variable {q : ℕ} {θ : ℝ}

theorem fibre_square117 {C : Type} (S : Finset C) (f : C → ℝ) (p : C → Fin q) :
    (∑ b ∈ S, ∑ c ∈ S, if p c = p b then f b * f c else 0) =
      ∑ i, (∑ b ∈ S, if p b = i then f b else 0)^2 := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun c _ => ?_
  simp [ite_mul]
  rw [mul_comm (f b)]

theorem one_kernel117 (θ : ℝ) (S : Finset (Fin q)) (f : Fin q → ℝ) :
    (∑ b ∈ S, ∑ c ∈ S, f b * f c * jump116 θ b c) =
      θ * (∑ b ∈ S, (f b)^2) + base116 q θ * (∑ b ∈ S, f b)^2 := by
  have he (b c : Fin q) : f b * f c * jump116 θ b c =
      (if c = b then θ * (f b)^2 else 0) + base116 q θ * (f b * f c) := by
    by_cases h : c = b <;> simp [jump116,h] <;> ring
  have hdiag : (∑ b ∈ S, ∑ c ∈ S, if c = b then θ * (f b)^2 else 0) =
      θ * (∑ b ∈ S, (f b)^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [sum_ite_eq',ite_eq_left hb]
  simp only [he,sum_add_distrib,hdiag,←mul_sum]
  rw [←sum_mul,sq]

theorem one_tensor117 (hq : 3 ≤ q) (ht : θ ≤ 0) (a : Fin q) (f : Fin q → ℝ) :
    (∑ b ∈ oneN117 a, ∑ c ∈ oneN117 a, f b * f c * jump116 θ b c) ≤
      θ^2 * (∑ b ∈ oneN117 a, (f b)^2) +
      (1-θ)^2 * ((∑ b ∈ oneN117 a, f b)^2 / ((q:ℝ)-1)) := by
  rw [one_kernel117,base116,div_mul_eq_mul_div,←mul_div_assoc]
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (ht.trans (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith only [ht,sq_nonneg θ]) (sq_nonneg _))
    (by linarith only [hq'])


theorem two_kernel117 (θ : ℝ) (S : Finset (Cell q)) (f : Cell q → ℝ) :
    (∑ b ∈ S, ∑ c ∈ S, f b * f c * (jump116 θ b.1 c.1 * jump116 θ b.2 c.2)) =
      θ^2 * (∑ b ∈ S, (f b)^2) + (base116 q θ)^2 * (∑ b ∈ S, f b)^2 +
      θ * base116 q θ * (∑ i, (∑ b ∈ S, if b.1 = i then f b else 0)^2) +
      θ * base116 q θ * (∑ j, (∑ b ∈ S, if b.2 = j then f b else 0)^2) := by
  have he (b c : Cell q) : f b * f c * (jump116 θ b.1 c.1 * jump116 θ b.2 c.2) =
      (if c = b then θ^2 * (f b)^2 else 0) + (base116 q θ)^2 * (f b * f c) +
      θ * base116 q θ * (if c.1 = b.1 then f b * f c else 0) +
      θ * base116 q θ * (if c.2 = b.2 then f b * f c else 0) := by
    by_cases h : c = b
    · simp [jump116,h]; ring
    by_cases hi : c.1 = b.1
    · have hj : c.2 ≠ b.2 := fun e => h (Prod.ext hi e)
      simp [jump116,h,hi,hj]; ring
    by_cases hj : c.2 = b.2 <;> simp [jump116,h,hi,hj] <;> ring
  have hdiag : (∑ b ∈ S, ∑ c ∈ S, if c = b then θ^2 * (f b)^2 else 0) =
      θ^2 * (∑ b ∈ S, (f b)^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [sum_ite_eq',ite_eq_left hb]
  simp only [he,sum_add_distrib,hdiag,←mul_sum]
  rw [←sum_mul,sq (∑ b ∈ S, f b),fibre_square117 S f Prod.fst,
    fibre_square117 S f Prod.snd]

theorem two_tensor117 (hq : 3 ≤ q) (ht : θ ≤ 0) (a : Cell q) (f : Cell q → ℝ) :
    (∑ b ∈ twoN117 a, ∑ c ∈ twoN117 a,
      f b * f c * (jump116 θ b.1 c.1 * jump116 θ b.2 c.2)) ≤
      θ^2 * (∑ b ∈ twoN117 a, (f b)^2) +
      (1-θ)^2 * ((∑ b ∈ twoN117 a, f b)^2 / ((q:ℝ)-1)^2) := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hb : θ * base116 q θ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht
    (div_nonneg (by linarith only [ht]) (by linarith only [hq']))
  rw [two_kernel117]
  refine le_trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg hb (sum_nonneg fun _ _ => sq_nonneg _))) ?_
  refine le_trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg hb (sum_nonneg fun _ _ => sq_nonneg _))) ?_
  rw [base116,div_pow,div_mul_eq_mul_div,←mul_div_assoc]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.fibre_square117
#print axioms PaperB.Overlap107.one_kernel117
#print axioms PaperB.Overlap107.one_tensor117
#print axioms PaperB.Overlap107.two_kernel117
#print axioms PaperB.Overlap107.two_tensor117
