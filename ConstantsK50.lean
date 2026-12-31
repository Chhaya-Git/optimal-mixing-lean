module
public import Regular50Replay

@[expose] public section

/-! Constants for the initial scale and for the grid. Only the
initial positive fraction and its list threshold enter these constants. -/
noncomputable section
open scoped Classical
open Finset Real PaperB ScalesD50
namespace ConstantsK50
set_option maxHeartbeats 1700000
variable {n q m M k₀ k N j : ℕ} {ℓ p₀ s c d x t z u A R H : ℝ}

def first (s c : ℝ) := (c+100)/s
def L (s c : ℝ) := exp (first s c)/8000
def base (s c : ℝ) := 4*L s c + 100
def B (s c : ℝ) := exp (base s c)/16
def level (s c ℓ : ℝ) := ⌈ℓ/L s c⌉₊

lemma growth (ht : 50 ≤ t) : 16000 ≤ exp t := by
  have he := Real.pow_div_factorial_le_exp 50 (by norm_num) 4
  refine le_trans ?_ (Real.exp_le_exp.mpr ht)
  norm_num [Nat.factorial] at he
  linarith

lemma linear (ht : 100 ≤ t) : t ≤ exp t/8000 := by
  have hh := growth (by linarith : 50 ≤ t/2)
  have hu : t/2 ≤ exp (t/2) := by linarith [Real.add_one_le_exp (t/2)]
  have he := mul_le_mul hh hu (by linarith) (exp_pos _).le
  rw [← exp_add,add_halves] at he
  linarith

lemma Lpos (s c : ℝ) : 0 < L s c := by unfold L; positivity

lemma base_le (s c : ℝ) : base s c ≤ B s c := by
  have h : 100 ≤ base s c := by unfold base; linarith [Lpos s c]
  unfold B
  linarith [linear h]

lemma L_le (s c : ℝ) : L s c ≤ B s c := by
  refine le_trans ?_ (base_le s c)
  unfold base
  linarith [Lpos s c]

lemma grid (s c : ℝ) : 56 * exp (2+2*L s c+base s c/16) ≤ B s c := by
  have hu : 50 + (2+2*L s c+base s c/16) ≤ base s c := by
    unfold base
    linarith [Lpos s c]
  have he := Real.exp_le_exp.mpr hu
  rw [exp_add] at he
  unfold B
  linarith only [he,mul_le_mul_of_nonneg_right (growth (le_refl 50))
    (exp_pos (2+2*L s c+base s c/16)).le,exp_pos (2+2*L s c+base s c/16)]

variable (hs : 0 < s) (h₁ : 4*s ≤ 1) (hc : 1 ≤ c)
include hs h₁ hc

lemma threshold : 4*c+100 ≤ first s c := by
  rw [first,le_div_iff₀ hs]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ c)]

lemma first_le : first s c ≤ L s c := linear (by linarith [threshold hs h₁ hc])

omit h₁ hc in
lemma initial : 112 * exp (2+c+(1-s)*first s c) ≤ L s c := by
  have h : 98 + (2+c+(1-s)*first s c) = first s c := by
    unfold first
    field_simp
    ring
  have he : 10^6 ≤ exp 98 := by
    have ht := Real.pow_div_factorial_le_exp 98 (by norm_num) 4
    norm_num [Nat.factorial] at ht
    linarith
  have hu := congrArg exp h
  rw [exp_add] at hu
  unfold L
  linarith only [hu,mul_le_mul_of_nonneg_right he
    (exp_pos (2+c+(1-s)*first s c)).le,exp_pos (2+c+(1-s)*first s c)]

end ConstantsK50
#print axioms ConstantsK50.initial
#print axioms ConstantsK50.grid
