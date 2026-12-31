module
public import BandsBR50

@[expose] public section

/-! Normalised signed tests on a single level and the upper triangle. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50
namespace ActivateBR50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {i j : ℤ}

open BandsBR50

def share (i j : ℤ) : ℝ := if i<j then 1 else if i=j then 1/2 else 0

lemma flip (i j : ℤ) : share i j + share j i = 1 := by
  unfold share
  split_ifs <;> norm_num <;> omega

lemma range (i j : ℤ) : 0 ≤ share i j ∧ share i j ≤ 1 := by
  unfold share;split_ifs <;> norm_num

def left (i : ℤ) (y u : V → ℝ) (x : V) :=
  if row u x=i then -(y x*u x)/(2*scale i) else 0

def active (i : ℤ) (y u : V → ℝ) (x : V) :=
  if scale i ≤ |u x| then share i (row u x)*y x else 0

def right (i : ℤ) (k : ℕ) (u : V → ℝ) (x : V) :=
  if scale i ≤ |u x| ∧ |u x| ≤ k*scale i then u x/scale i else 0

omit [Fintype V] in
lemma right_test (i : ℤ) (k : ℕ) (u : V → ℝ) (x : V) :
    |right i k u x| ≤ k ∧ (right i k u x ≠ 0 → 1 ≤ |right i k u x|) := by
  unfold right
  split
  · rename_i h
    rw [abs_div,abs_of_pos (pos i)]
    exact ⟨(div_le_iff₀ (pos i)).mpr h.2,fun _ => (one_le_div (pos i)).mpr h.1⟩
  simp

variable (hy : ∀ x, 0 ≤ y x)
include hy

omit [Fintype V] in
lemma right_range (i : ℤ) (u : V → ℝ) (x : V) :
    0 ≤ active i y u x ∧ active i y u x ≤ y x := by
  unfold active
  split
  · exact ⟨mul_nonneg (range _ _).1 (hy x),mul_le_of_le_one_left (hy x) (range _ _).2⟩
  exact ⟨le_rfl,hy x⟩

omit [Fintype V] in
lemma left_cap (i : ℤ) (u : V → ℝ) (x : V) :
    |left i y u x| ≤ y x := by
  unfold left
  split
  · rename_i he
    have hs := high (u x)
    change |u x| ≤ 2*scale (row u x) at hs
    rw [he] at hs
    rw [abs_div,abs_neg,abs_mul,abs_of_nonneg (hy x),
      abs_of_pos (mul_pos (by norm_num) (pos i)),div_le_iff₀ (mul_pos (by norm_num) (pos i))]
    exact mul_le_mul_of_nonneg_left hs (hy x)
  rw [abs_zero];exact hy x

lemma left_mass (i : ℤ) (u : V → ℝ) : mass (left i y u) ≤ P y u i := by
  unfold mass P
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  split
  · exact left_cap hy i u x
  rename_i h
  simp [left,h]

lemma small (i : ℤ) (u : V → ℝ) :
    mass (left i y u) + ∑ x, active i y u x ≤ 2*R y u i := by
  unfold mass R
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : scale i ≤ |u x|
  · rw [ite_eq_left hx]
    linarith only [left_cap hy i u x,(right_range hy i u x).2]
  have he : left i y u x = 0 := by
    unfold left
    split
    · rename_i ht
      have hf : u x=0 := by
        by_contra! h
        exact hx (ht ▸ (show scale (row u x) ≤ |u x| from low h))
      rw [hf,mul_zero,neg_zero,zero_div]
    rfl
  simp [he,active,hx]

lemma quadratic (i : ℤ) (k : ℕ) (u : V → ℝ) :
    ∑ x, active i y u x*right i k u x^2 ≤ total y u/scale i^2 := by
  rw [total,sum_div]
  refine sum_le_sum fun x _ => ?_
  unfold right
  split
  · rw [div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (right_range hy i u x).2 (sq_nonneg _)) (sq_nonneg _)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
  exact div_nonneg (mul_nonneg (hy x) (sq_nonneg _)) (sq_nonneg _)

end ActivateBR50
#print axioms ActivateBR50.small
#print axioms ActivateBR50.quadratic
