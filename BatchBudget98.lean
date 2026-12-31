module
public import Numbers98

@[expose] public section

namespace PaperB.Clear97
open Real

/-- The eleven layers of bounded branching cost less than d/8. -/
private theorem branching98 {d ℓ : ℝ} (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) :
    8*(1+4*65*ℓ)^11 ≤ d := by
  have hl₁ : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le hl₁
  have hconst : 8*(261:ℝ)^11 ≤ 10^6*ℓ := by linarith only [hl]
  calc
    _ ≤ 8*(261*ℓ)^11 := by
      gcongr
      linarith only [hl₁]
    _ = 8*261^11*ℓ^11 := by rw [mul_pow, mul_assoc]
    _ ≤ 10^6*ℓ*ℓ^11 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 10^6*ℓ^12 := by rw [mul_assoc, ← pow_succ']
    _ ≤ d := by rw [hd]; exact MarginU50.power hl (by decide)

/-- Closure of the initial batch together with the serial remainder,
including the last two rounds of unrestricted branching. -/
theorem batch_budget98 {d ℓ n u v : ℝ} (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hn : 0 ≤ n) (hu : u ≤ n/d^6) (hv : v ≤ n/d^9) :
    (u+v)*(1+4*65*ℓ)^11*(1+d)^2 ≤ n/d^3 := by
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hd₁ : 1 ≤ d := hd.symm ▸ one_le_exp_iff.mpr hl₀.le
  have hd₀ := zero_lt_one.trans_le hd₁
  have hsum : u+v ≤ 2*(n/d^6) := by
    rw [two_mul]
    exact add_le_add hu (hv.trans (div_le_div_of_nonneg_left hn (by positivity)
      (pow_le_pow_right₀ hd₁ (by decide))))
  have hbranch : (1+4*65*ℓ)^11 ≤ d/8 := by linarith only [branching98 hd hl]
  have htwo : 1+d ≤ 2*d := by linarith only [hd₁]
  calc
    _ ≤ 2*(n/d^6)*(1+4*65*ℓ)^11*(1+d)^2 := by gcongr
    _ ≤ 2*(n/d^6)*(d/8)*(2*d)^2 := by gcongr
    _ = n/d^3 := by field_simp; ring

/-- Ten low-degree rounds suffice even at p = d/(4ℓ). -/
theorem batch_rounds98 {d ℓ : ℝ} (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) :
    (25600*ℓ^2/d)^10 ≤ 1/d^9 := by
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have hconst : (25600:ℝ)^10 ≤ 10^6*ℓ^2 := by
    have hh := pow_le_pow_left₀ (by norm_num) hl 2
    linarith only [hh]
  have h : (25600*ℓ^2)^10 ≤ d := calc
    _ = 25600^10*ℓ^20 := by rw [mul_pow, ← pow_mul]
    _ ≤ 10^6*ℓ^2*ℓ^20 := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 10^6*ℓ^22 := by rw [mul_assoc, ← pow_add]
    _ ≤ d := by rw [hd]; exact MarginU50.power hl (by decide)
  rw [div_pow]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ d^10)).trans_eq
  field_simp

theorem batch_rounds_small98 {d ℓ : ℝ} (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) :
    (6400*ℓ^2/d)^10 ≤ 1/d^9 := by
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  apply le_trans _ (batch_rounds98 hd hl)
  gcongr
  norm_num

/-- Combining the per-round spectral factor with the palette lower bound. -/
theorem batch_rounds_palette98 {d ℓ p : ℝ} (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hp : d/(4*ℓ) ≤ p) : (1600*d/p^2)^10 ≤ 1/d^9 := by
  have hd₀ : 0 < d := hd.symm ▸ exp_pos _
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hp₀ := lt_of_lt_of_le (by positivity : 0 < d/(4*ℓ)) hp
  have h : d/p ≤ 4*ℓ :=
    (div_le_iff₀ hp₀).mpr ((div_le_iff₀' (by positivity)).mp hp)
  apply le_trans _ (batch_rounds98 hd hl)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = 1600*(d/p)^2/d := by field_simp
    _ ≤ 1600*(4*ℓ)^2/d := by gcongr
    _ = _ := by ring

/-- The prescribed integer batch size is positive. -/
theorem batch_floor98 {d n : ℝ} (hd : 0 < d) (hn : d^6 ≤ n) :
    let k := ⌊n/d^6⌋₊
    1 ≤ k ∧ (k:ℝ) ≤ n/d^6 := by
  have h : 1 ≤ n/d^6 := (one_le_div (by positivity)).mpr hn
  exact ⟨Nat.le_floor (by simpa using h), Nat.floor_le (zero_le_one.trans h)⟩

theorem batch_exists98 {d n : ℝ} (hd : 0 < d) (hn : d^6 ≤ n) :
    ∃ k : ℕ, k = ⌊n/d^6⌋₊ ∧ 1 ≤ k ∧ (k:ℝ) ≤ n/d^6 :=
  ⟨_,rfl,batch_floor98 hd hn⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.batch_rounds_palette98
#print axioms PaperB.Clear97.batch_exists98
#print axioms PaperB.Clear97.batch_budget98
#print axioms PaperB.Clear97.batch_rounds98
#print axioms PaperB.Clear97.batch_rounds_small98
#print axioms PaperB.Clear97.batch_floor98
