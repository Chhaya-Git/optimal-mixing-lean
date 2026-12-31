module
public import Graph72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Error73
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 PaperB.Network
variable {n d : ℕ} {ℓ x : ℝ}


namespace Price
variable (h : Data n d ℓ)
include h

omit h in
lemma powers (n : ℕ) (a : ℝ) (ha : 2 ≤ a) : (n:ℝ)+1 ≤ a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have hu := Nat.cast_nonneg (α:=ℝ) n
    have hv : 0 ≤ a^n := by linarith only [ih,hu]
    linarith only [mul_le_mul ih ha (by norm_num) hv,hu]

lemma inv : 1/(d:ℝ)^n ≤ 1/n := by
  have h₂ : 2 ≤ (d:ℝ) := by linarith only [h.hl,h.high]
  exact one_div_le_one_div_of_le h.hn
    (by linarith only [powers n d h₂])

lemma pay (hx : (n:ℝ)/d^3 ≤ x) : exp (-x) ≤ (d:ℝ)^3/n := by
  have hd := h.hd
  have hn := h.hn
  rw [exp_neg,inv_eq_one_div,le_div_iff₀ hn,div_mul_eq_mul_div,one_mul,div_le_iff₀ (exp_pos _)]
  linarith only [(div_le_iff₀ (by positivity : 0 < (d:ℝ)^3)).mp
    (hx.trans (le_trans (le_add_of_nonneg_right (by norm_num)) (Real.add_one_le_exp x)))]

lemma hp : 1 ≤ (d:ℝ) := by linarith only [h.high,h.hl]

lemma bySize : exp (-ScopeH50.size n d ℓ) ≤ (d:ℝ)^3/n := by
  apply pay h
  have hd := h.hd
  have hn := h.hn
  have hl := h.hℓ
  unfold ScopeH50.size ScopeH50.scale
  field_simp
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hp h)) (one_le_pow₀ (by linarith only [h.hl]))

lemma byRow : exp (-(n*ℓ/(d:ℝ)^3)) ≤ (d:ℝ)^3/n := by
  apply pay h
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right h.hn.le (by linarith only [h.hl])) (by positivity)

lemma byFrac (hx : 0 < x) (hy : x ≤ 200) : exp (-(n*ℓ/x)) ≤ (d:ℝ)^3/n := by
  apply pay h
  have hd := h.hd
  have hn := h.hn
  field_simp
  linarith only [hy,h.hl,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) (hp h)) h.hℓ.le]
#print axioms byRow
end Price

end Error73
