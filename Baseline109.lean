module
public import BaselineHit109
public import Micro109

@[expose] public section

/-! The product on any subset of the near-uniform rows is at least the
fixed-draw cover probability, up to a factor exp(-1/10000). -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

theorem Scale.baseline_log109 {q d : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r) :
    Draw84.p d (q-1) * exp (-(1/10000)) ≤
      exp ((q:ℝ) * (-(exp (-r)*(1+200*(ℓ*sourceTheta q))))) := by
  have hq : (100:ℝ) ≤ q := by linarith only [H.many]
  have h₁ : 100 ≤ q := by exact_mod_cast hq
  have h₂ : q ≤ d := by
    exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hp := Draw84.p_pos (k:=q-1) (d:=d) (by omega) (by omega)
  have hm := log_p_upper (k:=q-1) (d:=d) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hm
  have hw := missing_lower hq H.low H.eqn
  have ht := H.source_bounds.1
  have hℓ : 0 ≤ ℓ := by linarith only [H.lp]
  have hu := mul_le_mul_of_nonneg_right H.upper (mul_nonneg hℓ ht.le)
  have hv := mul_le_mul_of_nonneg_left H.baseline_exp109 hℓ
  rw [←log_le_iff_le_exp (mul_pos hp (exp_pos _)),log_mul hp.ne' (exp_pos _).ne',log_exp]
  linarith only [hm,hw,hu,hv,H.micro109,mul_le_mul_of_nonneg_right H.high (exp_pos (-r)).le]

theorem baseline109 {q d : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r)
    (S : Finset (Fin q)) (f : Fin q → ℝ)
    (hf : ∀ k ∈ S, 1 - 50*sourceTheta q ≤ q*f k) :
    Draw84.p d (q-1) * exp (-(1/10000)) ≤
      ∏ k ∈ S, PaperB.OneColumn.hit (((1-sourceTheta q)*d)*f k) := by
  have ht := H.source_bounds.1
  have hℓ : 0 ≤ ℓ := by linarith only [H.lp]
  have hε : ℓ*sourceTheta q ≤ 1/1000 := by
    linarith only [H.micro109,mul_le_mul_of_nonneg_right H.lp (mul_nonneg hℓ ht.le)]
  let v := -(exp (-r)*(1+200*(ℓ*sourceTheta q)))
  have hv : v ≤ 0 := by unfold v; exact neg_nonpos.mpr (by positivity)
  have hb : (∏ _k ∈ S, exp v) ≤
      ∏ k ∈ S, PaperB.OneColumn.hit (((1-sourceTheta q)*d)*f k) := by
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun k hk =>
      hit_lower109 hε H.baseline_exp109 (H.baseline_mean109 (hf k hk))
  rw [←Real.exp_sum,sum_const,nsmul_eq_mul] at hb
  have hc : (S.card:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast (show S.card ≤ q by simpa using card_le_univ S)
  exact H.baseline_log109.trans ((exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right hc hv)).trans hb)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.baseline_log109
#print axioms PaperB.Overlap107.baseline109
