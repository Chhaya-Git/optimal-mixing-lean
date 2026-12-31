module
public import DecayBD50

@[expose] public section

/-! A density threshold at the square root log degree scale. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EnsembleY50 ScopeH50 GraphY50 EdgesT50
namespace ThresholdBD50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B S T X : Finset V}
  {d n j s t : ℕ} {ℓ p a b u : ℝ}

open PriceBD50 DensityM50

def density (ℓ : ℝ) := ⌈20*ℓ/log ℓ⌉₊

def radius (n : ℕ) (ℓ : ℝ) := (n:ℝ)*√ℓ/exp ℓ

def limit (ℓ : ℝ) := 4*(density ℓ:ℝ)

variable (H : Data n d ℓ)
include H

lemma lower : 20*ℓ ≤ (density ℓ:ℝ)*log ℓ :=
  (div_le_iff₀ (by linarith [(logarithm H).1] : 0 < log ℓ)).mp (Nat.le_ceil _)

lemma min : 2 ≤ density ℓ := by
  by_contra! h
  have hh : (density ℓ:ℝ) < 2 := by exact_mod_cast h
  linarith only [lower H,(logarithm H).2,H.hℓ,
    mul_lt_mul_of_pos_right hh (by linarith [(logarithm H).1] : 0 < log ℓ)]

lemma pos : 0 < limit ℓ := by
  have h : 0 < density ℓ := by have := min H; omega
  unfold limit
  positivity

lemma upper : limit ℓ * log ℓ ≤ 84*ℓ := by
  have hp := H.hℓ
  have hl : 0 < log ℓ := by linarith [(logarithm H).1]
  have he : (density ℓ:ℝ) < 20*ℓ/log ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht := mul_lt_mul_of_pos_right he hl
  rw [add_mul,div_mul_cancel₀ _ hl.ne'] at ht
  unfold limit
  linarith only [ht,hp,(logarithm H).2]

lemma root : log ℓ * exp (log ℓ / 4) ≤ √ℓ := by
  have hl := H.hℓ
  have he : exp (log ℓ / 4)^4 = ℓ := by
    rw [← exp_nat_mul,show (↑(4:ℕ):ℝ) * (log ℓ/4) = log ℓ by norm_num;ring,exp_log hl]
  have h : log ℓ ≤ exp (log ℓ / 4) := by
    by_contra! h
    have ht := pow_lt_pow_left₀ h (exp_pos _).le (by decide : (4:ℕ) ≠ 0)
    linarith only [he,ht,ChooseD50.logarithm H.min,hl]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [← pow_two,Real.le_sqrt (by positivity) hl.le,← pow_mul]
  exact he.le

theorem base :
    4*exp 1*d*(√ℓ/d)/density ℓ ≤ exp (-(log ℓ/4)) := by
  have hj : 0 < density ℓ := by have := min H; omega
  have hd := H.hd
  have hl := H.hℓ
  have hp : 0 < log ℓ := by linarith [(logarithm H).1]
  have he : 4*exp 1 ≤ 20 := by linarith [exp_one_lt_d9]
  have ht := mul_le_mul_of_nonneg_left (root H) (by positivity : 0 ≤ 20*√ℓ)
  have hu := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ √ℓ*(log ℓ*exp (log ℓ/4)))
  have hlog : 0 < log ℓ := by linarith [(logarithm H).1]
  rw [exp_neg,← one_div]
  field_simp
  apply le_of_mul_le_mul_right _ hlog
  linarith only [ht,hu,Real.sq_sqrt hl.le,lower H]

theorem half : bracket d (density ℓ) (√ℓ/d) ≤ 1/2 := by
  have hp := H.hℓ
  have hd := H.hd
  have hr : 1 ≤ √ℓ := by rw [Real.le_sqrt (by norm_num) hp.le]; linarith [H.hl]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (base H) (density ℓ))
    (by positivity : 0 ≤ 2*exp 1/(√ℓ/d))).trans ?_
  rw [← exp_nat_mul]
  have hs : exp ((density ℓ:ℝ)* -(log ℓ/4)) ≤ exp (-(ℓ+4)) :=
    exp_le_exp.mpr (by linarith only [lower H,H.hl])
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*exp 1/(√ℓ/d))).trans ?_
  rw [exp_neg,exp_add,H.log,show (4:ℝ)=1+3 by norm_num,exp_add]
  field_simp
  linarith only [le_mul_of_one_le_right (exp_pos 3).le hr,add_one_le_exp 3]

lemma fit : 4*(√ℓ/d) ≤ 1 := by
  have hd := H.hd
  have hs : √ℓ ≤ ℓ := by
    rw [Real.sqrt_le_iff]
    exact ⟨H.hℓ.le,le_self_pow₀ (by linarith [H.hl]) (by decide)⟩
  field_simp
  linarith only [H.large,hs,H.hℓ,le_self_pow₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 4 ≠ 0)]

end ThresholdBD50
#print axioms ThresholdBD50.upper
#print axioms ThresholdBD50.half
