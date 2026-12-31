module
public import MassY50

@[expose] public section

/-! Change the Bernoulli parameter to place the regular edge
count at a mode. The loss is at most exp d. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace ModeY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open MassY50 PatternY50

structure Data (n d k m : ℕ) : Prop where
  min : 2 ≤ n
  degree : d < n
  edges : 2*k = n*(n-1)
  total : n*d = 2*m

variable (h : Data n d k m)
include h

lemma count : m ≤ k := by
  have he := Nat.mul_le_mul_left n (show d ≤ n-1 from Nat.le_sub_one_of_lt h.degree)
  rw [h.total,← h.edges] at he
  omega

lemma params :
    (d:ℝ)/n ≤ (m:ℝ)/(k+1) ∧ (m:ℝ)/(k+1) ≤ exp (2/(n:ℝ))*((d:ℝ)/n) := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast h.min
  have hn' : 0 < (n:ℝ) := by linarith
  have h₁ : 2*(k:ℝ) = (n:ℝ)*(n-1) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by have := h.min; omega : 1 ≤ n),Nat.cast_one]
      using congrArg Nat.cast (α:=ℕ) (β:=ℝ) h.edges
  have h₂ : (n:ℝ)*d = 2*(m:ℝ) := by exact_mod_cast h.total
  constructor
  · field_simp
    linarith only [congrArg (fun t => t*(d:ℝ)) h₁,
      congrArg (fun t => t*(n:ℝ)) h₂,mul_nonneg (sub_nonneg.mpr hn) (Nat.cast_nonneg (α:=ℝ) d)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
  field_simp
  linarith only [congrArg (fun t => t*((n:ℝ)+2)*(d:ℝ)) h₁,
    congrArg (fun t => t*(n:ℝ)^2) h₂,
    show 0 ≤ (n:ℝ)^2*d by positivity,Nat.cast_nonneg (α:=ℝ) d]

lemma compare :
    bin ((m:ℝ)/(k+1)) k m ≤ exp d * bin ((d:ℝ)/n) k m := by
  have h₁ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.min; omega)
  have h₂ : (n:ℝ)*d = 2*(m:ℝ) := by exact_mod_cast h.total
  have hp : (m:ℝ)/(k+1) < 1 := (div_lt_one (by positivity)).mpr (by
    exact_mod_cast Nat.lt_succ_of_le (count h))
  have he : exp (2/(n:ℝ)) ^ m = exp d := by
    rw [← exp_nat_mul]
    congr 1
    field_simp
    linarith
  have ht := mul_le_mul
    (pow_le_pow_left₀ (by positivity) (params h).2 m)
    (pow_le_pow_left₀ (sub_nonneg.mpr hp.le) (sub_le_sub_left (params h).1 1) (k-m))
    (pow_nonneg (sub_nonneg.mpr hp.le) _) (by positivity)
  rw [mul_pow,he] at ht
  unfold bin weight
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (k.choose m))]

theorem lower :
    1 ≤ ((k:ℝ)+1)*exp d * bin ((d:ℝ)/n) k m := by
  have hp : (m:ℝ)/(k+1) < 1 := (div_lt_one (by positivity)).mpr (by
    exact_mod_cast Nat.lt_succ_of_le (count h))
  rw [mul_assoc]
  exact (MassY50.lower (by positivity) hp (by field_simp) (count h)).trans
    (mul_le_mul_of_nonneg_left (compare h) (by positivity))

end ModeY50
#print axioms ModeY50.lower
