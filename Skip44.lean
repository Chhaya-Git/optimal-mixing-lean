module
public import Window44

@[expose] public section

/-! A tail bound for the number of skipped coordinates in a finite product. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind)

namespace Skip44

private lemma single_moment {X : Type*} [Fintype X]
    (μ : X → ℝ) (F : X → Prop) (p : ℝ)
    (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hF : ∑ x, μ x * ind (F x) ≤ p) :
    ∑ x, μ x * exp (ind (F x)) ≤ exp (2*p) := by
  calc
    ∑ x, μ x * exp (ind (F x))
        ≤ ∑ x, (μ x + 2 * (μ x * ind (F x))) := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : F x
      · rw [Rare44.ind_pos h, mul_one]
        linarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le (h0 x)]
      · rw [Rare44.ind_neg h, exp_zero]
        ring_nf
        exact le_rfl
    _ = 1 + 2 * ∑ x, μ x * ind (F x) := by rw [sum_add_distrib, h1, mul_sum]
    _ ≤ exp (2*p) := by linarith [add_one_le_exp (2*p)]

private lemma exponent {ℓ N : ℝ} (hl : 10^36 ≤ ℓ) (hn : N ≤ exp ℓ) :
    -(exp ℓ / ℓ^3) + N * (2 * exp (-ℓ / 10^6)) ≤ -(2 * exp ℓ / ℓ^10) := by
  have hp : 0 < ℓ := by linarith
  have tiny := Loss44.tiny (y := (-ℓ/10^6)/3) hl (by linarith)
  have small : 4*ℓ^3*exp (-ℓ/10^6) ≤ 1 := by
    have ht := pow_le_pow_left₀ (by positivity) tiny 3
    rw [mul_pow, ← exp_nat_mul, show (↑(3:ℕ) : ℝ) * ((-ℓ/10^6)/3)
        = -ℓ/10^6 by norm_num; ring] at ht
    linarith
  have h1 : N * (2 * exp (-ℓ/10^6)) ≤ exp ℓ / ℓ^3 / 2 := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * exp (-ℓ/10^6))).trans ?_
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left small (exp_pos ℓ).le]
  have h2 : 2 * exp ℓ / ℓ^10 ≤ exp ℓ / ℓ^3 / 2 := by
    have h7 : 4 ≤ ℓ^7 := by
      have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : (2:ℝ) ≤ ℓ) 7
      linarith
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem skip_tail {J : Type*} [Fintype J] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)]
    {μ : ∀ j, Ωc j → ℝ} {ℓ : ℝ} (hl : 10^36 ≤ ℓ)
    (hn : (Fintype.card J : ℝ) ≤ exp ℓ)
    (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1)
    (skip : ∀ j, Ωc j → Prop)
    (hskip : ∀ j, ∑ x, μ j x * ind (skip j x) ≤ exp (-ℓ / 10^6)) :
    ∑ ω : (∀ j, Ωc j), (∏ j, μ j (ω j)) * ind (exp ℓ / ℓ^3 < ∑ j, ind (skip j (ω j)))
      ≤ exp (-(2 * exp ℓ / ℓ^10)) := by
  let t := exp ℓ / ℓ^3
  let p := exp (-ℓ / 10^6)
  let S (ω : ∀ j, Ωc j) := ∑ j, ind (skip j (ω j))
  have mgf : ∑ ω, (∏ j, μ j (ω j)) * exp (S ω)
      ≤ exp ((Fintype.card J : ℝ) * (2*p)) := by
    calc
      ∑ ω, (∏ j, μ j (ω j)) * exp (S ω) =
          ∏ j, ∑ x, μ j x * exp (ind (skip j x)) := by
        simp only [S, exp_sum]
        exact Clipped44.mean_prod μ (fun j x => exp (ind (skip j x)))
      _ ≤ ∏ _j : J, exp (2*p) :=
        prod_le_prod₀ (fun j _ => sum_nonneg fun x _ =>
          mul_nonneg (hμ0 j x) (exp_pos _).le)
          (fun j _ => single_moment (μ j) (skip j) p (hμ0 j) (hμ1 j) (hskip j))
      _ = exp ((Fintype.card J : ℝ) * (2*p)) := by
        rw [prod_const, card_univ, exp_nat_mul]
  calc
    ∑ ω : (∀ j, Ωc j), (∏ j, μ j (ω j)) * ind (t < S ω)
        ≤ exp (-t) * ∑ ω, (∏ j, μ j (ω j)) * exp (S ω) := by
      rw [mul_sum]
      refine sum_le_sum fun ω _ => ?_
      rw [mul_left_comm, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => hμ0 j (ω j))
      by_cases h : t < S ω
      · rw [Rare44.ind_pos h]
        exact one_le_exp_iff.mpr (by linarith)
      · rw [Rare44.ind_neg h]
        exact (exp_pos _).le
    _ ≤ exp (-t) * exp ((Fintype.card J : ℝ) * (2*p)) :=
      mul_le_mul_of_nonneg_left mgf (exp_pos _).le
    _ ≤ exp (-(2 * exp ℓ / ℓ^10)) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (exponent hl hn)

end Skip44
#print axioms Skip44.skip_tail
