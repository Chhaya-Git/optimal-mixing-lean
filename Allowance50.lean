module
public import Compare50
public import Coarse50

@[expose] public section

/-! Numerical allowances for the empirical transfer. The range of
second moments uses the cutoff n/(d² ℓ¹³) of the paper. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48
open PaperB Independent44 Frame45 Stable50 Compare50 Moves49 Rates49
namespace Allowance50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {ℓ K u d κ δ n : ℝ}

def cutoff (n d ℓ : ℝ) := n/(d^2*ℓ^13)

lemma wide (hℓ : 10^36 ≤ ℓ) : ℓ^13 ≤ exp ℓ := by
  have h1 : 1 ≤ ℓ := by linarith
  have h := Scale49.wide hℓ
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [← pow_mul,← pow_mul,sq_sqrt (exp_pos _).le] at h'
  exact (pow_le_pow_right₀ h1 (by decide : 13 ≤ 4*128*2)).trans h'

lemma margins (hℓ : 10^36 ≤ ℓ) (hd : ℓ^13 ≤ d) (hn : d^6 ≤ n) :
    0 < n/ℓ^10 ∧ (1+d)^5 ≤ (n/ℓ^10)/512 ∧ d ≤ cutoff n d ℓ := by
  have h1 : 1 ≤ ℓ := by linarith
  have h2 := (one_le_pow₀ h1).trans hd
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨by positivity,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    have h := pow_le_pow_left₀ (by positivity) (show 1+d ≤ 2*d by linarith) 5
    have h3 : 16384 * ℓ^10 ≤ d := by
      have h4 : 16384 ≤ ℓ^3 := by linarith [le_self_pow₀ h1 (by decide : 3 ≠ 0)]
      exact (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ℓ^10)).trans
        ((pow_add ℓ 3 10).symm.trans_le hd)
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ℓ^10),
      mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ d^5),hn]
  · rw [cutoff, le_div_iff₀ (by positivity)]
    have h4 := pow_le_pow_right₀ h2 (by decide : 4 ≤ 6)
    linarith only [h4,hn,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ d^3)]

lemma price (hℓ : 10^36 ≤ ℓ) (hd : ℓ^13 ≤ d) (hn : d^6 ≤ n)
    (hu : 0 ≤ u) (hu' : u ≤ ℓ^2) (hδ : δ ≤ cutoff n d ℓ) :
    12*u*(1+d)^2 * (64 * (δ+d)) ≤ (n/ℓ^10)/16 := by
  have h1 : 1 ≤ ℓ := by linarith
  have h2 := (one_le_pow₀ h1).trans hd
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h3 : 0 ≤ cutoff n d ℓ := by unfold cutoff; positivity
  have h4 := (margins hℓ hd hn).2.2
  calc
    _ ≤ 12*u*(1+d)^2 * (64 * (2 * cutoff n d ℓ)) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 12*ℓ^2*(2*d)^2 * (64 * (2 * cutoff n d ℓ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hu' (by norm_num))
        (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity))
        (by positivity)
    _ ≤ _ := by
      unfold cutoff
      field_simp
      linarith

end Allowance50
#print axioms Allowance50.margins
#print axioms Allowance50.price
