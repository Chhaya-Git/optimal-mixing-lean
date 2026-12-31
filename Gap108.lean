module
public import Reference107
public import Thinning84
public import Positive84

@[expose] public section

/-! The exponential rate of isolated colourings supplies the coupon
margin directly, without an asymptotic estimate for the probability of
hitting every name. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Draw84
set_option maxHeartbeats 1200000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ}

/-- Successive requirements each cost at least the unconditional miss
probability on the negative log scale. -/
theorem cover_exp {z : ℝ} (hz : 0 ≤ z) (d m : ℕ) (hm : (m:ℝ)*z ≤ 1) :
    cover z d m ≤ exp (-(m:ℝ)*(1-z)^d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at hm ⊢
    have hm' : (m:ℝ)*z ≤ 1 := by linarith only [hm,hz]
    have h := miss_next hz d m hm
    have h' := mul_le_mul_of_nonneg_right (add_one_le_exp (-((1-z)^d)))
      (cover_nonneg hz d m hm')
    rw [show -((m:ℝ)+1)*(1-z)^d = -((1-z)^d) + -(m:ℝ)*(1-z)^d by ring,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hm') (exp_pos _).le)
    linarith only [h,h']

theorem log_p_upper {k : ℕ} (hk : 0 < k) (hd : k ≤ d) :
    log (p d k) ≤ -(k:ℝ)*(1-1/(k:ℝ))^d := by
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  apply (log_le_iff_le_exp (p_pos hk hd)).mpr
  exact cover_exp (by positivity) d k (by rw [mul_div_cancel₀ _ hp.ne'])

private theorem log_miss_lower {Q : ℝ} (hQ : 2 < Q) :
    -(1/(Q-2)) ≤ log (1-1/(Q-1)) := by
  have h₁ : 0 < Q-1 := by linarith
  have h₂ : 0 < Q-2 := by linarith
  have h₃ : 0 < 1-1/(Q-1) := sub_pos.mpr ((div_lt_one h₁).mpr (by linarith))
  have h := log_le_sub_one_of_pos (inv_pos.mpr h₃)
  have hi : (1-1/(Q-1))⁻¹ = 1+1/(Q-2) := by
    rw [show 1-1/(Q-1) = (Q-2)/(Q-1) by field_simp;ring, inv_div]
    field_simp
    ring
  rw [log_inv,hi] at h
  linarith only [h]

/-- A lower bound on the expected number of missing names, including the
two different denominators in the palette and the density. -/
theorem missing_lower {r Q : ℝ} (hq : 100 ≤ Q) (hr : 300 ≤ r) (hd : (d:ℝ) = r*Q) :
    Q*exp (-r) - 3*r*exp (-r) ≤ (Q-1)*(1-1/(Q-1))^d := by
  have h₁ : 0 < Q-1 := by linarith
  have h₂ : 0 < Q-2 := by linarith
  have h₃ : 0 < 1-1/(Q-1) := sub_pos.mpr ((div_lt_one h₁).mpr (by linarith))
  have h₄ : -r + -(2*r/(Q-2)) ≤ (d:ℝ)*log (1-1/(Q-1)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (log_miss_lower
      (show 2 < Q by linarith)) (Nat.cast_nonneg d))
    rw [hd]
    field_simp
    ring
  have h₅ : (Q-1)*(2*r/(Q-2)) ≤ 3*r-1 := by
    rw [← mul_div_assoc,div_le_iff₀ h₂]
    linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ r-1 by linarith),hr]
  have he := exp_le_exp.mpr h₄
  rw [exp_add,exp_nat_mul,exp_log h₃] at he
  have h₆ := (mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*r/(Q-2))))
    (exp_pos (-r)).le).trans he
  linarith only [mul_le_mul_of_nonneg_left h₆ h₁.le,
    mul_le_mul_of_nonneg_right h₅ (exp_pos (-r)).le]

theorem rate_m_gap {r : ℝ} (hq : (100:ℝ) ≤ q) (hr : 300 ≤ r) (hd : (d:ℝ) = r*q)
    (hs : 0 ≤ Draw84.rate d q) :
    (q:ℝ)*exp (-r) - (log q - r/2) ≤ 3*r*exp (-r) := by
  have h₀ : 0 < (q:ℝ) := by linarith only [hq]
  have h₁ : 100 ≤ q := by exact_mod_cast hq
  have h₂ : q ≤ d := by
    exact_mod_cast (show (q:ℝ) ≤ d by rw [hd]; exact le_mul_of_one_le_left h₀.le (by linarith))
  have hc := log_p_upper (k:=q-1) (d:=d) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hc
  have h₃ : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one h₀).mpr (by linarith))
  have he : (d:ℝ)/2 * log (1-1/(q:ℝ)) ≤ -r/2 := by
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h₃)
      (show 0 ≤ (d:ℝ)/2 by positivity)).trans_eq ?_
    rw [hd]
    field_simp
    ring
  unfold Draw84.rate at hs
  linarith only [hs,he,hc,missing_lower hq hr hd]

theorem Profile.m_gap (D : Profile x P) {r : ℝ} (hq : (100:ℝ) ≤ q)
    (hr : 300 ≤ r) (hd : (d:ℝ) = r*q) (hs : 0 ≤ Draw84.rate d q) :
    (q:ℝ)*exp (-r) - (log q - r/2) ≤ 10*r*exp (-r) := by
  have hr' : 0 < r := by
    have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr D.len
    exact pos_of_mul_pos_left (hd ▸ hd') (Nat.cast_nonneg q)
  exact (rate_m_gap hq hr hd hs).trans (by gcongr;norm_num)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cover_exp
#print axioms PaperB.Overlap107.log_p_upper
#print axioms PaperB.Overlap107.missing_lower
#print axioms PaperB.Overlap107.rate_m_gap
#print axioms PaperB.Overlap107.Profile.m_gap
