module
public import Steps44

@[expose] public section
open Real
namespace Loss44

/-- Uniform slack for the window iteration. -/
noncomputable def tol : ℝ := 1 / 100000

theorem factors {A : ℝ} (hn : 0 ≤ A) (h : A ≤ tol) :
    (1 + A) ^ 2 / (1 - tol) ^ 2 ≤ 1 + 1 / 10000 := by
  have hx : (1+A)^2 ≤ (1+tol)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hp : 0 < (1 - tol)^2 := by norm_num [tol]
  rw [div_le_iff₀ hp]
  exact hx.trans (by norm_num [tol])

theorem tiny {ℓ y : ℝ} (hl : 10^36 ≤ ℓ) (hy : y ≤ -(ℓ / 10^14)) :
    ℓ * exp y ≤ 1 / 10^6 := by
  have h : 0 < ℓ := by linarith
  let t := ℓ / (2*10^14)
  have ht : 0 ≤ t := by unfold t; positivity
  have hte : t ≤ exp t := by linarith [Real.add_one_le_exp t]
  have low : t^2 ≤ exp (-y) := by
    have hy' : t + t ≤ -y := by unfold t; linarith
    calc t^2 ≤ (exp t)^2 := pow_le_pow_left₀ ht hte 2
         _ = exp (t+t) := by rw [sq, exp_add]
         _ ≤ exp (-y) := Real.exp_le_exp.mpr hy'
  have hsq : ℓ * 10^6 ≤ t^2 := by
    unfold t
    have aux := mul_le_mul_of_nonneg_right hl h.le
    linarith
  have hx := hsq.trans low
  rw [Real.exp_neg] at hx
  have hmul := mul_le_mul_of_nonneg_right hx (Real.exp_pos y).le
  rw [inv_mul_cancel₀ (Real.exp_pos y).ne'] at hmul
  linarith

theorem errors {ℓ b A N p : ℝ} (hl : 10^36 ≤ ℓ)
    (hb : 9/100 * ℓ ≤ b) (hA : 0 < A) (hN : 0 < N)
    (hcap : 8*N*A^2*ℓ ≤ 1)
    (hdel : ℓ * p ≤ 1 / 10^6) :
    ℓ * (2 * (exp (-(tol ^ 2 * b / 4)) + exp (-ℓ / 10 ^ 6)) +
        (exp (-((1:ℝ) ^ 2 / (8 * N * A ^ 2))) + p)) ≤ 1 / 10000 := by
  have h1 := tiny hl (y:=-(tol^2*b/4)) (by unfold tol; linarith)
  have h2 := tiny hl (y:= -ℓ/10^6) (by linarith)
  have hh : ℓ ≤ (1:ℝ)^2 / (8*N*A^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h3 := tiny hl (y:= -((1:ℝ)^2/(8*N*A^2))) (by linarith)
  linarith
end Loss44
#print axioms Loss44.errors
namespace Loss44
theorem exp8 {ℓ : ℝ} (hl : 0 < ℓ) : ℓ^8 ≤ 8^8 * exp ℓ := by
  have h : ℓ ≤ 8 * exp (ℓ/8) := by linarith [Real.add_one_le_exp (ℓ/8)]
  have h8 := pow_le_pow_left₀ hl.le h 8
  rw [mul_pow, ← Real.exp_nat_mul] at h8
  norm_num at h8 ⊢
  convert h8 using 2
  ring_nf

theorem small_cap {ℓ A N C : ℝ} (hl : 10^36 ≤ ℓ)
    (hC : 1 ≤ C) (hscale : 10^10 * C^2 ≤ ℓ)
    (hN : 0 ≤ N) (hsize : N ≤ exp ℓ) (ha : 0 < A)
    (ha' : A * exp ℓ ≤ C * ℓ^3) :
    A ≤ tol ∧ 8*N*A^2*ℓ ≤ 1 := by
  have h : 0 < ℓ := by linarith
  have hCp : 0 < C := by linarith
  have hbig : 10^10 * C^2 * ℓ^7 ≤ 8^8 * exp ℓ := calc
    _ ≤ ℓ * ℓ^7 := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = ℓ^8 := by ring
    _ ≤ _ := exp8 h
  have bound : 8 * C^2 * ℓ^7 ≤ exp ℓ := by
    linarith [show 0 < C^2 * ℓ^7 by positivity]
  constructor
  · have le4 : 100000 ≤ ℓ^4 := by
      have hb : 100 ≤ ℓ := by linarith
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hb 4
      linarith
    have hlc : 100000 ≤ 8 * C * ℓ^4 := by
      linarith [mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ ℓ^4)]
    have hx := mul_le_mul_of_nonneg_right hlc (by positivity : 0 ≤ C * ℓ^3)
    have hy : 100000 * A * exp ℓ ≤ exp ℓ := by
      linarith
    have hz := le_of_mul_le_mul_right (show 100000 * A * exp ℓ ≤ 1 * exp ℓ by linarith) (exp_pos ℓ)
    unfold tol
    linarith
  · have hx := pow_le_pow_left₀ (by positivity) ha' 2
    have h0 : 8 * exp ℓ * A^2 * ℓ ≤ 1 := by
      apply le_of_mul_le_mul_right _ (exp_pos ℓ)
      linarith [mul_le_mul_of_nonneg_right hx h.le]
    calc
      _ ≤ 8 * exp ℓ * A ^ 2 * ℓ := by gcongr
      _ ≤ 1 := h0

end Loss44
#print axioms Loss44.small_cap

namespace Loss44

/-- A window upper bound on the untruncated mean controls the cap size. -/
lemma cap_slope {q ℓ r R K B A : ℝ}
    (hq : 0 < q) (hl : 1 ≤ ℓ) (hB : 0 < B) (hK : 1 ≤ K)
    (hr : r = exp ℓ / q) (hr0 : 0 < r) (hrℓ : r ≤ ℓ)
    (hRlo : r ≤ R) (hRhi : 1 + R ≤ 3 * ℓ)
    (hA : A = B * exp (-R) * (1 + R))
    (hwin : q * exp (-r) ≤ K * ℓ) :
    A * exp ℓ ≤ (3 * B * K) * ℓ ^ 3 := by
  have hrq : r * q = exp ℓ := by rw [hr]; field_simp
  have hR : 0 < 1 + R := by linarith
  have hℓ : 0 < ℓ := by linarith
  have h0 : 0 < K := by linarith
  rw [hA]
  calc B * exp (-R) * (1 + R) * exp ℓ
     = B * (1 + R) * r * (q * exp (-R)) := by rw [← hrq]; ring
   _ ≤ B * (3 * ℓ) * ℓ * (K * ℓ) := by
      have hqR : q * exp (-R) ≤ K * ℓ := le_trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hRlo)) hq.le) hwin
      gcongr
   _ = _ := by ring

end Loss44
#print axioms Loss44.cap_slope
