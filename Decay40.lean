module
public import Lower40

@[expose] public section

/-! From entropy tensorisation with an additive error to decay of
relative entropy up to that same error. -/
open Finset Real Flags Flags.Secant
open scoped Classical
noncomputable section
namespace Flags.Secant.Chain
variable {Ω T V : Type*} [Fintype Ω] [Fintype V] [Nonempty V] {p g : Ω → ℝ}
  {X : V → Update Ω T} {K b : ℝ}

def withDefect (p : Ω → ℝ) (X : V → Update Ω T) (K b : ℝ) : Prop :=
  ∀ g, (∀ i, 0 ≤ g i) → tot p g = 1 →
    ent p g ≤ K * (∑ x, tot p ((X x).conditionalEnt p g)) + b

lemma defect_step (hp : ∀ i, 0 < p i) (hk : 0 < K) (ha : withDefect p X K b)
    (hg : ∀ i, 0 ≤ g i) (hm : tot p g = 1) :
    ent p (heatBath p X g) - b ≤ (1 - (K * Fintype.card V)⁻¹) * (ent p g - b) := by
  have h := ha g hg hm
  simp_rw [← Update.loss_eq_conditional _ hp] at h
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hk hn)
  have hh := mul_le_mul_of_nonneg_left (entropy_convex (X := X) hp hg) (mul_pos hk hn).le
  rw [← mul_assoc _ _ (∑ _, _), mul_assoc K _ (↑(Fintype.card V) : ℝ)⁻¹, mul_inv_cancel₀ hn.ne'] at hh
  rw [← mul_assoc _ (1-_) _, mul_sub _ 1, mul_one, mul_inv_cancel₀ (mul_pos hk hn).ne']
  linarith only [h, hh]

theorem defect_decay (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hk : 1 ≤ K) (hb : 0 ≤ b)
    (ha : withDefect p X K b) (hg : ∀ i, 0 ≤ g i) (hm : tot p g = 1) (t : ℕ) :
    ent p ((heatBath p X)^[t] g) ≤ b +
      exp (-(t:ℝ)/(K * Fintype.card V)) * ent p g := by
  let D := K * Fintype.card V
  have hk' : 0 < K := by linarith
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hk (by exact_mod_cast Fintype.card_pos)
  have hnon : 0 ≤ 1-D⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hD)
  have hstep : 1-D⁻¹ ≤ exp (-D⁻¹) := by linarith only [Real.add_one_le_exp (-D⁻¹)]
  have ht : ent p ((heatBath p X)^[t] g) - b ≤
      (1-D⁻¹)^t * (ent p g - b) := by
    clear hstep
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      refine (defect_step hp hk' ha ?_ ?_).trans (mul_le_mul_of_nonneg_left ih hnon)
      · clear ih
        induction t with
        | zero => exact hg
        | succ k h => rw [Function.iterate_succ_apply']; exact heatBath_nn hp h
      · clear ih
        induction t with
        | zero => exact hm
        | succ k h => rw [Function.iterate_succ_apply', tot_heatBath hp]; exact h
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hb) (pow_nonneg hnon _))
  have h_ent := entropy_nonnegative hp hs hg
  have hex := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnon hstep t) h_ent
  rw [← exp_nat_mul, show (t:ℝ) * -D⁻¹ = -(t:ℝ)/(K * Fintype.card V) by unfold D; ring] at hex
  linarith only [ht', hex]

end Flags.Secant.Chain
