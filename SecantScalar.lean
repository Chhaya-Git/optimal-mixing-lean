module
public import FlagsEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Order.Monotone.Union

@[expose] public section

/-!
# A secant estimate for a signed fluctuation

The derivative of homogeneous entropy of a square in the direction of a
weighted fluctuation is bounded by the entropy of its weighted square
plus twice its energy, after dividing the derivative by two. All sums are
taken with the same finite measure. The argument allows zero rates and zeros
of the function, without differentiating a logarithm there.
-/

open Real Set
noncomputable section
namespace Flags

private def secantAux (a s : ℝ) : ℝ :=
  s * log (s^2) - (1 + log a) * s - s^3 / (3*a)

private lemma secantAux_eq (a : ℝ) :
    secantAux a = fun s => 2 * (s * log s) - (1 + log a) * s - s^3 / (3*a) := by
  funext s
  unfold secantAux
  rw [Real.log_pow]
  push_cast
  ring

private lemma secantAux_deriv {a s : ℝ} (ha : 0 < a) (hs : s ≠ 0) :
    HasDerivAt (secantAux a) (log (s^2/a) + 1 - s^2/a) s := by
  rw [secantAux_eq, Real.log_div (pow_ne_zero _ hs) ha.ne', Real.log_pow]
  convert! (((Real.hasDerivAt_mul_log hs).const_mul 2).sub
    ((hasDerivAt_id' s).const_mul (1 + log a))).sub
    (((hasDerivAt_id' s).pow 3).div_const (3*a)) using 1
  push_cast
  ring

private lemma secantAux_antitone {a : ℝ} (ha : 0 < a) : Antitone (secantAux a) := by
  have hc : Continuous (secantAux a) := by
    rw [secantAux_eq]
    fun_prop
  have hm (D : Set ℝ) (hD : Convex ℝ D) (h0 : 0 ∉ interior D) :
      AntitoneOn (secantAux a) D := by
    have hs (s : ℝ) (hs : s ∈ interior D) : s ≠ 0 := by
      rintro rfl
      exact h0 hs
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => log (s^2/a) + 1 - s^2/a) hD hc.continuousOn
      (fun s h => (secantAux_deriv ha (hs s h)).hasDerivWithinAt)
    intro s h
    linarith only [Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_ne_zero (hs s h)) ha)]
  exact (hm _ (convex_Iic 0) (by simp)).Iic_union_Ici (hm _ (convex_Ici 0) (by simp))

/-- Scalar inequality uniform over all positive choices of scale. -/
theorem secant_scalar (f u : ℝ) {a : ℝ} (ha : 0 < a) :
    (f-u)*(f * log (f^2) - u * log (u^2)) ≤
    (f-u)^2 * (1 + log a + ((f^2 + f*u + u^2)/3) / a) := by
  have h : (f-u)*(secantAux a f - secantAux a u) ≤ 0 := by
    rcases le_total u f with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
        (sub_nonpos.mpr (secantAux_antitone ha h))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (sub_nonneg.mpr (secantAux_antitone ha h))
  unfold secantAux at h
  rw [← sub_nonpos]
  convert! h using 1
  ring

private lemma secant_atom (f u : ℝ) {r E : ℝ} (hr : 0 ≤ r) (hE : 0 ≤ E)
    (hs : 0 < r * (f-u)^2 → 0 < E) :
    r * (f-u) * (f * log (f^2)) - (r * (u * log (u^2))) * (f-u) ≤
    r * (f-u)^2 * log (r * (f-u)^2/E) +
      r * (f-u)^2 + E * ((f^2+f*u+u^2)/3) := by
  have hh : 0 ≤ (f^2+f*u+u^2)/3 := by
    nlinarith only [sq_nonneg (f+u), sq_nonneg f, sq_nonneg u]
  rcases (mul_nonneg hr (sq_nonneg (f-u))).eq_or_lt with hz | hz
  · rcases mul_eq_zero.mp hz.symm with h | h
    · simpa only [h, zero_mul, sub_zero, zero_add] using mul_nonneg hE hh
    have hd := sq_eq_zero_iff.mp h
    simpa [hd] using mul_nonneg hE hh
  have hc : r * (f-u)^2 * (((f^2+f*u+u^2)/3)/(r * (f-u)^2 / E)) =
      E * ((f^2+f*u+u^2)/3) := by
    rw [div_div_eq_mul_div, mul_div_cancel₀ _ hz.ne', mul_comm]
  have ht := mul_le_mul_of_nonneg_left (secant_scalar f u (div_pos hz (hs hz))) hr
  linarith only [ht, hc]

variable {Ω : Type*} [Fintype Ω]

/-- Centring of the fluctuation against functions of the conditional mean and
rate suffices. No lower bound on the rate, support of f or size of an atom
is used. -/
theorem secant_bound {pi f u r : Ω → ℝ} (hp : ∀ i, 0 < pi i) (hr : ∀ i, 0 ≤ r i)
    (hf : tot pi (fun i => (f i)^2) = 1)
    (hcent : ∀ k : ℝ → ℝ → ℝ, (∑ i, pi i * (k (u i) (r i) * (f i - u i))) = 0) :
    (∑ i, pi i * (r i * (f i - u i) * (f i * log ((f i)^2)))) ≤
    ent pi (fun i => r i * (f i - u i)^2) + 2 * tot pi (fun i => r i * (f i - u i)^2) := by
  let X := fun i => r i * (f i - u i)^2
  let H := fun i => ((f i)^2 + f i * u i + (u i)^2)/3
  let E := tot pi X
  have hx (i) : 0 ≤ X i := mul_nonneg (hr i) (sq_nonneg _)
  have he : 0 ≤ E := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hx i)
  have hH : tot pi H ≤ 1 := by
    rw [← hf, ← add_zero (tot pi H), ← hcent (fun a _ => a)]
    unfold tot
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    unfold H
    linarith only [sq_nonneg (f i - u i)]
  have hsum : (∑ i, pi i * (r i * (f i - u i) * (f i * log ((f i)^2)))) - 0 ≤
      ent pi X + tot pi X + E * tot pi H := by
    rw [← hcent (fun a b => b * (a * log (a^2))), ent_eq_dual hp hx]
    change _ ≤ (∑ i, pi i * (X i * log (X i / E))) + (∑ i, pi i * X i) +
      E * (∑ i, pi i * H i)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, ← mul_add, mul_left_comm E, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (secant_atom (f i) (u i) (hr i) he (tot_pos hp hx i)) (hp i).le
  change _ ≤ ent pi X + 2 * tot pi X
  dsimp [E] at hsum he
  linarith only [hsum, mul_le_mul_of_nonneg_left hH he]

#print axioms secant_scalar
#print axioms secant_bound
end Flags
