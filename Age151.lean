module
public import Main149

@[expose] public section

/-! Explicit and asymptotic time ranges in which the initial-colour statistic
separates a heat-bath start from equilibrium. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter

theorem age_criterion151 {n d k : ℕ} (hn : 2 ≤ n)
    (h : 0 < k → log (64*(k:ℝ)) + 2*k*((d:ℝ)/n + 1/((n:ℝ)-1)) < 2*log n) :
    16*(k:ℝ)*((1+(d:ℝ)/n)^k)^2 < ((n:ℝ)/2*(1-1/(n:ℝ))^k)^2 := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := sub_pos.mpr hn'
  have hm : 0 < 1-1/(n:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using hn'))
  have ha : 0 < 1+(d:ℝ)/n := by positivity
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp only [Nat.cast_zero,mul_zero,zero_mul,pow_zero,mul_one]
    positivity
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hm)
  rw [log_inv,show (1-1/(n:ℝ))⁻¹ = 1+1/((n:ℝ)-1) by
    rw [show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp, inv_div]
    field_simp
    ring] at hl
  have hb : log (1+(d:ℝ)/n) - log (1-1/(n:ℝ)) ≤ (d:ℝ)/n + 1/((n:ℝ)-1) := by
    linarith only [log_le_sub_one_of_pos ha,hl]
  suffices 64*(k:ℝ)*((1+(d:ℝ)/n)^k)^2 < (n:ℝ)^2*((1-1/(n:ℝ))^k)^2 by
    linarith only [this]
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity : (n:ℝ)^2 ≠ 0)
      (by positivity),log_pow,log_pow,log_pow,log_pow,log_pow,Nat.cast_ofNat]
  linarith only [h hk,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) k)]

theorem age151 {n d k : ℕ} (hn : 2 ≤ n)
    (hk : (k:ℝ) ≤ (n:ℝ)*log n/(100*((d:ℝ)+2))) :
    16*(k:ℝ)*((1+(d:ℝ)/n)^k)^2 < ((n:ℝ)/2*(1-1/(n:ℝ))^k)^2 := by
  apply age_criterion151 hn
  intro hk'
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn' : 1 < (n:ℝ) := by linarith only [hn2]
  have hp : 0 < (n:ℝ)-1 := sub_pos.mpr hn'
  have hl := log_pos hn'
  have ht := (le_div_iff₀ (by positivity)).mp hk
  have hs : 64*(k:ℝ) ≤ (n:ℝ)*(log n/2) := by
    linarith only [ht,Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) d)]
  have hlog := log_le_log (by positivity) hs
  rw [log_mul (by positivity : (n:ℝ) ≠ 0) (by positivity)] at hlog
  have ht' : 1/((n:ℝ)-1) ≤ 2/n :=
    (div_le_div_iff₀ hp (by positivity)).mpr (by linarith only [hn2])
  have hu : 2*(k:ℝ)*((d:ℝ)/n + 1/((n:ℝ)-1)) ≤ log n/50 := by
    refine (mul_le_mul_of_nonneg_left
      (add_le_add_right ht' ((d:ℝ)/n)) (by positivity : 0 ≤ 2*(k:ℝ))).trans ?_
    rw [← add_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [ht]
  linarith only [hu,hlog,log_le_sub_one_of_pos (half_pos hl),hl]

/-- A finite correction to the leading time, valid uniformly over degrees. -/
theorem age_near151 {n d k : ℕ} (hn : 2 ≤ n)
    (hk : (k:ℝ) ≤ (n:ℝ)*(log n - log (32 * log n) - 2)/(2*((d:ℝ)+1))) :
    16*(k:ℝ)*((1+(d:ℝ)/n)^k)^2 < ((n:ℝ)/2*(1-1/(n:ℝ))^k)^2 := by
  apply age_criterion151 hn
  intro hk'
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans hn'
  have hp : 0 < (n:ℝ)-1 := sub_pos.mpr hn'
  have hl := log_pos hn'
  have hpos : 0 ≤ log (32 * log (n:ℝ)) := by
    apply log_nonneg
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h₂
    linarith only [h₂,log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ (n:ℝ) by exact_mod_cast hn)]
  have ht := (le_div_iff₀ (by positivity)).mp hk
  have hsmall : 2*(k:ℝ) ≤ (n:ℝ)*log n := by
    linarith only [ht,hn₀,mul_nonneg hn₀.le hpos,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) d)]
  have hlog := log_le_log (by positivity : 0 < 64*(k:ℝ))
    (show 64*(k:ℝ) ≤ (n:ℝ)*(32*log n) by linarith only [hsmall])
  rw [log_mul hn₀.ne' (by positivity)] at hlog
  have hmain : 2*(k:ℝ)*((d:ℝ)+1)/n ≤ log n - log (32 * log n) - 2 := by
    rw [div_le_iff₀ hn₀]
    linarith only [ht]
  have herr : 2*(k:ℝ)/((n:ℝ)*((n:ℝ)-1)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact hsmall.trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hn₀) hn₀.le)
  rw [show 2*(k:ℝ)*((d:ℝ)/n + 1/((n:ℝ)-1)) =
    2*(k:ℝ)*((d:ℝ)+1)/n + 2*(k:ℝ)/((n:ℝ)*((n:ℝ)-1)) by field_simp; ring]
  linarith only [hlog,hmain,herr]

theorem age_eventually151 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d k : ℕ,
      (k:ℝ) ≤ (1-ε)*n*log n/(2*((d:ℝ)+1)) →
      16*(k:ℝ)*((1+(d:ℝ)/n)^k)^2 < ((n:ℝ)/2*(1-1/(n:ℝ))^k)^2 := by
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hl.eventually (eventually_ge_atTop ((log (64/ε) + 1)/(ε/2)))] with n hn hc
  intro d k hk
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hu : log (32 * log (n:ℝ)) + 2 ≤ ε * log n := by
    have hp : 0 < ε/2 * log (n:ℝ) := mul_pos (half_pos hε) (log_pos hn')
    rw [show 32 * log (n:ℝ) = 64/ε * (ε/2 * log n) by field_simp; ring,
      log_mul (by positivity) hp.ne']
    linarith only [(div_le_iff₀ (half_pos hε)).mp hc,log_le_sub_one_of_pos hp]
  apply age_near151 hn
  refine hk.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.age_criterion151
#print axioms PaperB.Overlap107.age151
#print axioms PaperB.Overlap107.age_near151
#print axioms PaperB.Overlap107.age_eventually151
