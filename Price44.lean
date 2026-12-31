module
public import Window44

@[expose] public section

/-! Absorb the fluctuation cost of the cap into the remaining deletion budget. -/

noncomputable section
namespace Price44
open Real Window44

variable {q ℓ K r R B a : ℝ} {k : ℕ} {i : Fin 5}

lemma exp_lower (hl : 10^36 ≤ ℓ) : ℓ^10 ≤ exp ℓ := by
  have hlp : 0 < ℓ := by linarith
  have h : ℓ ≤ 11 * exp (ℓ/11) := by linarith [Real.add_one_le_exp (ℓ/11)]
  have h11 := pow_le_pow_left₀ hlp.le h 11
  rw [mul_pow, ← Real.exp_nat_mul, show (11 : ℕ) * (ℓ/11) = ℓ by push_cast; ring] at h11
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 11^11 by norm_num)
  calc
    11^11 * ℓ^10 ≤ ℓ * ℓ^10 :=
      mul_le_mul_of_nonneg_right (by linarith : (11:ℝ)^11 ≤ ℓ) (by positivity)
    _ = ℓ^11 := by ring
    _ ≤ _ := h11

lemma slope_sq (H : Window q ℓ K r R B a k i) :
    16 * (a * exp ℓ)^2 ≤ ℓ^10 := by
  have hl := H.pos
  have ha := H.small.1
  have hB : 0 < B := by linarith [Slack44.B_ge H.hB]
  have hq : 0 < q := (Slack44.q_eq (ℓ:=ℓ) rfl H.hr H.hr0).2
  have h1 : 1 ≤ ℓ := by linarith [H.hmin]
  have hsc := Loss44.cap_slope hq h1 hB H.hK
    H.hr H.hr0 H.hrℓ (by linarith [(Slack44.R_sub_le H.hB H.hlarge H.hr0 H.hrℓ
      (vb i).1 (vb i).2 H.hR).1]) H.hh.2 H.ha H.hwin
  have h2 := pow_le_pow_left₀ (by positivity) hsc 2
  have h3 := mul_le_mul_of_nonneg_right H.hsize (show 0 ≤ ℓ^6 by positivity)
  calc
    _ ≤ ℓ^7 := by linarith only [h2, h3, show 0 < ℓ^7 by positivity]
    _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)

theorem price (H : Window q ℓ K r R B a k i) :
    exp (-((1:ℝ)^2 / (8 * exp ℓ * a^2))) + exp (-(2 * exp ℓ / ℓ^10)) ≤
      exp (-(exp ℓ / ℓ^10)) := by
  have hl := H.pos
  have ha := H.small.1
  have hcap : 2 * exp ℓ / ℓ^10 ≤ (1:ℝ)^2 / (8 * exp ℓ * a^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [slope_sq H]
  have h1 : 1 ≤ exp ℓ / ℓ^10 := (one_le_div (by positivity)).mpr (exp_lower H.hmin)
  have h2 : 2 ≤ exp (exp ℓ / ℓ^10) := by
    linarith only [h1, add_one_le_exp (exp ℓ / ℓ^10)]
  calc
    _ ≤ exp (-(2 * exp ℓ / ℓ^10)) + exp (-(2 * exp ℓ / ℓ^10)) :=
      add_le_add_left (exp_le_exp.mpr (neg_le_neg hcap)) _
    _ = 2 * exp (-(2 * exp ℓ / ℓ^10)) := (two_mul _).symm
    _ ≤ exp (exp ℓ / ℓ^10) * exp (-(2 * exp ℓ / ℓ^10)) :=
      mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end Price44
#print axioms Price44.price
