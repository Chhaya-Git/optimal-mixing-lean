module
public import Main126

@[expose] public section

/-! A vanishing first moment and bounded third moment transfer through
a density with bounded second moment. Neither weight needs normalization. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1500000

theorem weighted_cauchy130 {W : Type} [Fintype W] (P X b : W → ℝ) (hp : ∀ w, 0 ≤ P w) :
    (∑ w, P w * X w * b w)^2 ≤ (∑ w, P w * (X w)^2) * (∑ w, P w * (b w)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun w => √(P w) * X w) (fun w => √(P w) * b w)
  have he (w : W) : √(P w) * X w * (√(P w) * b w) = P w * X w * b w := by
    rw [mul_mul_mul_comm,←sq,sq_sqrt (hp w),mul_assoc]
  simpa only [he,mul_pow,sq_sqrt (hp _)] using h

theorem holder130 {W : Type} [Fintype W] (P X b : W → ℝ)
    (hp : ∀ w, 0 ≤ P w) (hb : ∀ w, 0 ≤ b w) :
    (∑ w, P w * X w * b w)^4 ≤ (sq125 P X)^2 * (∑ w, P w * b w) *
      (∑ w, P w * (b w)^3) := by
  have hx := weighted_cauchy130 P X b hp
  have hy := weighted_cauchy130 (fun w => P w * b w) (fun _ => 1) b
    (fun w => mul_nonneg (hp w) (hb w))
  have he (w : W) : P w * b w * b w ^ 2 = P w * b w ^ 3 := by ring
  have hf (w : W) : P w * b w * b w = P w * b w ^ 2 := by ring
  simp only [one_pow,mul_one,he,hf] at hy
  have hs := pow_le_pow_left₀ (sq_nonneg _) hx 2
  rw [←pow_mul,mul_pow] at hs
  rw [mul_assoc]
  exact hs.trans (mul_le_mul_of_nonneg_left hy (sq_nonneg _))

theorem transfer130 {ι : Type} {l : Filter ι} {W : ι → Type} [∀ n, Fintype (W n)]
    {P X b : ∀ n, W n → ℝ} (hp : ∀ n w, 0 ≤ P n w) (hb : ∀ n w, 0 ≤ b n w)
    (hX : ∃ C : ℝ, ∀ᶠ n in l, sq125 (P n) (X n) ≤ C)
    (h3 : ∃ C : ℝ, ∀ᶠ n in l, ∑ w, P n w * (b n w)^3 ≤ C)
    (h1 : Tendsto (fun n => ∑ w, P n w * b n w) l (nhds 0)) :
    Tendsto (fun n => ∑ w, P n w * X n w * b n w) l (nhds 0) := by
  obtain ⟨C,hC⟩ := hX
  obtain ⟨D,hD⟩ := h3
  have hu : Tendsto (fun n => C^2 * (∑ w, P n w * b n w) * D) l (nhds 0) := by
    simpa only [mul_zero,zero_mul] using (h1.const_mul (C^2)).mul_const D
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hC,hD,hu.eventually (gt_mem_nhds (pow_pos hε 4))] with n hx hz ht
  have h0 : 0 ≤ sq125 (P n) (X n) :=
    sum_nonneg fun w _ => mul_nonneg (hp n w) (sq_nonneg _)
  have h₁ : 0 ≤ ∑ w, P n w * b n w :=
    sum_nonneg fun w _ => mul_nonneg (hp n w) (hb n w)
  have h₃ : 0 ≤ ∑ w, P n w * (b n w)^3 :=
    sum_nonneg fun w _ => mul_nonneg (hp n w) (pow_nonneg (hb n w) _)
  have hg := (holder130 (P n) (X n) (b n) (hp n) (hb n)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hx 2) h₁) hz
      h₃ (mul_nonneg (sq_nonneg C) h₁))
  rw [Real.dist_eq,sub_zero]
  by_contra! h
  have hε' := pow_le_pow_left₀ hε.le h 4
  rw [(show Even (4:ℕ) from even_two_mul 2).pow_abs] at hε'
  exact (not_lt_of_ge (hε'.trans hg)) ht

end PaperB.Overlap107
#print axioms PaperB.Overlap107.weighted_cauchy130
#print axioms PaperB.Overlap107.holder130
#print axioms PaperB.Overlap107.transfer130
