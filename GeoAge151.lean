module
public import Age151

@[expose] public section

/-! For a geometric variance bound the time estimate loses only a constant
inside the logarithm, uniformly in the growth factor. -/
noncomputable section
namespace PaperB.Overlap107
open Real

theorem geo_age_sharp151 {n k : ℕ} {b : ℝ} (hn : 2 ≤ n) (hb : 1 ≤ b)
    (hk : (k:ℝ) ≤ (n:ℝ)*(log (n:ℝ) + log b - log 32 - 1/16)/(2*(b+1))) :
    16*((n:ℝ)/(2*b)*((1+b/n)^k)^2) < ((n:ℝ)/2*(1-1/(n:ℝ))^k)^2 := by
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 1 < (n:ℝ) := by linarith only [hn2]
  have hn₀ := zero_lt_one.trans hn'
  have hp : 0 < (n:ℝ)-1 := sub_pos.mpr hn'
  have hb₀ := zero_lt_one.trans_le hb
  have hm : 0 < 1-1/(n:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ hn₀).mpr (by simpa using hn'))
  have ha : 0 < 1+b/n := by positivity
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hm)
  rw [log_inv,show (1-1/(n:ℝ))⁻¹ = 1+1/((n:ℝ)-1) by
    rw [show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp,inv_div]
    field_simp
    ring] at hl
  have hdiff : log (1+b/n) - log (1-1/(n:ℝ)) ≤ b/n + 1/((n:ℝ)-1) := by
    linarith only [log_le_sub_one_of_pos ha,hl]
  have ht := (le_div_iff₀ (by positivity)).mp hk
  have hmain : 2*(k:ℝ)*(b+1)/n ≤ log n + log b - log 32 - 1/16 := by
    rw [div_le_iff₀ hn₀]
    linarith only [ht]
  have herr : 2*(k:ℝ)/((n:ℝ)*((n:ℝ)-1)) < 1/16 := by
    have hlog := log_le_sub_one_of_pos (show 0 < (n:ℝ)*b/32 by positivity)
    rw [log_div (by positivity) (by norm_num),log_mul hn₀.ne' hb₀.ne'] at hlog
    have hsmall : log n + log b - log 32 - 1/16 < ((n:ℝ)-1)*(b+1)/16 := by
      linarith only [hlog,hn2,mul_le_mul_of_nonneg_right hn2 hb₀.le]
    rw [div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ b+1 by positivity)
    linarith only [ht,mul_lt_mul_of_pos_left hsmall hn₀]
  have hsum : 2*(k:ℝ)*(b/n + 1/((n:ℝ)-1)) < log n + log b - log 32 := by
    rw [show 2*(k:ℝ)*(b/n + 1/((n:ℝ)-1)) =
      2*(k:ℝ)*(b+1)/n + 2*(k:ℝ)/((n:ℝ)*((n:ℝ)-1)) by field_simp; ring]
    linarith only [hmain,herr]
  have hpow : 32*((1+b/n)^k)^2 < (n:ℝ)*b*((1-1/(n:ℝ))^k)^2 := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by norm_num : (32:ℝ) ≠ 0) (by positivity),
      log_mul (by positivity : (n:ℝ)*b ≠ 0) (by positivity),
      log_mul hn₀.ne' hb₀.ne',log_pow,log_pow,log_pow,log_pow,Nat.cast_ofNat]
    linarith only [hsum,mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg (α:=ℝ) k)]
  rw [mul_pow ((n:ℝ)/2)]
  field_simp at hpow ⊢
  linarith only [hpow]

theorem geo_age151 {n k : ℕ} {b : ℝ} (hn : 2 ≤ n) (hb : 1 ≤ b)
    (hk : (k:ℝ) ≤ (n:ℝ)*(log (n:ℝ) + log b - log 32 - 2)/(2*(b+1))) :
    16*((n:ℝ)/(2*b)*((1+b/n)^k)^2) < ((n:ℝ)/2*(1-1/(n:ℝ))^k)^2 := by
  apply geo_age_sharp151 hn hb
  refine hk.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.geo_age_sharp151
#print axioms PaperB.Overlap107.geo_age151
