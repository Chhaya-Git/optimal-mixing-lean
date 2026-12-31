module
public import DeviationD50

@[expose] public section

/-! A deterministic sum over dyadic levels of the reciprocal.
The last level controls singleton sites as well. -/
noncomputable section
open scoped Classical
open Finset Real Rare44
namespace ScalesD50
set_option maxHeartbeats 1800000
variable {I : Type*} [Fintype I] {p : I → ℝ} {ℓ n u : ℝ} {N j : ℕ}

def r (j : ℕ) := (2:ℝ)^j

def price (u : ℝ) (j : ℕ) := r j * u

def many (p : I → ℝ) (u : ℝ) (j : ℕ) := mass fun v => price u j < p v

def trunc (p : I → ℝ) (u : ℝ) (j : ℕ) := ∑ v, min (p v) (price u j)

lemma one (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num)

lemma mono (h : j ≤ N) : r j ≤ r N := pow_le_pow_right₀ (by norm_num) h

lemma next (j : ℕ) : r (j+1) = r j * 2 := pow_succ _ _

structure schedule (ℓ u : ℝ) (N : ℕ) : Prop where
  large : 10^36 ≤ ℓ
  ratio : 1/ℓ ≤ u
  wide : ℓ ≤ (r N)^2
  short : price u N < 1

lemma schedule.pos (h : schedule ℓ u N) : 0 < u :=
  (one_div_pos.mpr (by linarith [h.large])).trans_le h.ratio

lemma schedule.narrow (h : schedule ℓ u N) (hj : j ≤ N) : r j ≤ ℓ := by
  have h0 : 0 < ℓ := by linarith [h.large]
  have hp := h.short
  unfold price at hp
  have he := mul_le_mul_of_nonneg_left h.ratio (by linarith [one N] : 0 ≤ r N)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ h0] at he
  linarith only [mono hj,he,mul_le_mul_of_nonneg_right hp.le h0.le]

lemma reserve (h : schedule ℓ u N) (hn : 0 ≤ n) (hj : j ≤ N) :
    n/(r j)^10 + n/ℓ^16/2 ≤ 2*(n/(r j)^2) := by
  have h1 : 1 ≤ ℓ := by linarith [h.large]
  have h2 := one j
  have h3 : 0 < r j := by linarith
  have h4 := (pow_le_pow_left₀ h3.le (h.narrow hj) 2).trans
    (pow_le_pow_right₀ h1 (by decide : 2 ≤ 16))
  linarith only [div_le_div_of_nonneg_left hn (by positivity) h4,
    div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_right₀ h2 (by decide : 2 ≤ 10)),
    show 0 ≤ n/(r j)^2 by positivity]

lemma last (h : schedule ℓ u N) (hn : 0 ≤ n) :
    n/(r N)^10 + n/ℓ^16/2 ≤ n/ℓ^4 := by
  have h1 : 1 ≤ ℓ := by linarith [h.large]
  have h2 : ℓ^5 ≤ (r N)^10 := by
    have h3 := pow_le_pow_left₀ (by positivity) h.wide 5
    rw [← pow_mul] at h3
    exact h3
  have h3 : n/ℓ^5 ≤ n/ℓ^4 / 2 := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hn (by positivity)
      (by rw [pow_succ ℓ 4]; gcongr; linarith [h.large])
  linarith only [h3,div_le_div_of_nonneg_left hn (by positivity) h2,
    div_le_div_of_nonneg_left hn (by positivity) (pow_le_pow_right₀ h1 (by decide : 4 ≤ 16))]

end ScalesD50
#print axioms ScalesD50.schedule.narrow
#print axioms ScalesD50.last
