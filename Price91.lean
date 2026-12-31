module
public import Edge91

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Real

/-- Keep k copies of the exact rate, including its exact coverage
term. This does not require a separate lower bound for log p₀. -/
theorem retain_rate {p q t n k d ℓ b : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hn : 0 ≤ n) (hb : b = n*(1-t))
    (hk : k ≤ n-b) (hd : 0 ≤ d) (ha : d/(q-1) ≤ ℓ) (hl : log q ≤ ℓ)
    (s : ℝ) :
    (n-b)*log p + (n*d/2)*log (1-t^2/p) + k*s ≤
      k*(log q + d/2*log (1-1/q) + s) + (n-k)*ℓ := by
  have hq := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have hb0 : 0 ≤ b := hb.symm ▸ mul_nonneg hn (sub_nonneg.mpr hu)
  have ht0 : 0 ≤ n-b := by rw [hb]; nlinarith
  have hkn : k ≤ n := by linarith
  have he : log (1-1/q) ≤ 0 :=
    log_nonpos (sub_nonneg.mpr ((div_le_one hq0).mpr hq.le)) (sub_le_self _ (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left (proper_log hp hpq ht hu)
    (show 0 ≤ n*d/2 by positivity)
  have h₂ : n*d/2 * (2*(1-t)/(q-1)) ≤ b*ℓ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ha hb0)
    rw [hb]
    exact le_of_eq (by ring)
  have h₃ := mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0 < p) hpq) ht0
  have h₄ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hk)
  have h₅ := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr hkn) hd) he
  linarith only [h₁,h₂,h₃,h₄,h₅]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.retain_rate
