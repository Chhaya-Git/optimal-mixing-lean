module
public import Centre48

@[expose] public section

/-! Short-list reduction for any real field on the finite list-colouring
space. The probability of exceeding the empirical bound is not assumed.
Its contribution weighted by the field is kept on the right. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rare44
open Redraw48 Frame45 Spectral45 Stationary45
namespace Sweep48
set_option maxHeartbeats 1900000

theorem small {ℓ : ℝ} (hl : 10^36 ≤ ℓ) :
    Terminal48.price ℓ + Centre45.price ℓ (exp ℓ ^ 350) ≤ 1/32 := by
  have hl0 : 0 < ℓ := by linarith
  have hD : (16:ℝ) ≤ Size45.D ℓ := by exact_mod_cast Size45.lower hl
  set d := exp ℓ
  have d1 : 1000 ≤ d := by have := add_one_le_exp ℓ; linarith
  have d0 : 0 < d := by linarith
  have hshort : exp (-ℓ / 10^6) ≤ 1/200 := by
    rw [neg_div, exp_neg, one_div]
    have h1 : 200 ≤ exp (ℓ / 10^6) := by linarith [add_one_le_exp (ℓ/10^6)]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h1
  have hin : 400 * ℓ ≤ Terminal48.b ℓ := by
    unfold Terminal48.b
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    have e : 400*ℓ*2*ℓ^10 = 800*ℓ^11 := by ring
    rw [e]
    linarith [Size45.big hl, pow_pos hl0 11]
  have h1 : 1 ≤ Terminal48.b ℓ := by linarith
  set E := exp (-Terminal48.b ℓ)
  have he : 0 ≤ E := (exp_pos _).le
  have he1 : exp (-(exp ℓ / ℓ^10)) ≤ E := by
    change exp _ ≤ exp _
    apply exp_le_exp.mpr
    rw [← Terminal48.b_twice ℓ]
    linarith
  have he2 : E / Terminal48.b ℓ ≤ E := div_le_self he h1
  have hd400 : E * d^400 ≤ 1 := by
    have h2 : exp (400 * ℓ) = d^400 := by
      rw [show (400:ℝ) * ℓ = ((400:ℕ):ℝ) * ℓ by norm_num, exp_nat_mul]
    rw [← h2, show E = exp (-Terminal48.b ℓ) by rfl, ← exp_add]
    exact exp_le_one_iff.mpr (by linarith)
  set r := d / (2 * (Size45.D ℓ:ℝ))
  have hr : 0 ≤ r := by positivity
  have hr1 : r ≤ d := by unfold r; rw [div_le_iff₀ (by positivity)]; nlinarith
  set S := ∑ k ∈ range 4, r ^ k
  have hs : 0 ≤ S := by positivity
  have hd : 1 ≤ d := by linarith
  have hs3 : S ≤ 4*d^3 := by
    have h := sum_le_sum (s := range 4) (f := fun k => r^k) (g := fun _ => d^3)
      fun k hk => (pow_le_pow_left₀ hr hr1 k).trans
        (pow_le_pow_right₀ hd (by have := mem_range.mp hk; omega))
    simpa [S] using h
  have hq : 2*d / Size45.D ℓ ≤ d := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hq0 : 0 ≤ 2*d / Size45.D ℓ := by positivity
  have hsup : 1 + 2*d / Size45.D ℓ * S ≤ 5*d^4 := by
    have hc := mul_le_mul hq hs3 hs d0.le
    linarith [show 1 ≤ d^4 by exact one_le_pow₀ hd]
  have ht : E * d^354 ≤ 1/1000 := by
    have h1000 : 1000 ≤ d^46 := d1.trans (le_self_pow₀ hd (by norm_num))
    have h := mul_le_mul_of_nonneg_left h1000 (show 0 ≤ E * d^354 by positivity)
    rw [show E*d^354*d^46 = E*d^400 by ring] at h
    linarith
  have ht1 : S * (E / Terminal48.b ℓ) ≤ 4*(E*d^354) := by
    have hp : d^3 ≤ d^354 := pow_le_pow_right₀ hd (by norm_num)
    exact (mul_le_mul (hs3.trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
      he2 (div_nonneg he (by linarith)) (by positivity)).trans_eq (by ring)
  have ht2 : Centre45.price ℓ (d^350) ≤ 10 * (E*d^354) := by
    change 2*d^350*exp (-(exp ℓ / ℓ^10))*(1 + 2*d / Size45.D ℓ * S) ≤ _
    exact (mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 2*d^350))
      hsup (by positivity) (by positivity)).trans_eq (by ring)
  change 2 * exp (-ℓ / 10^6) + S * (E / Terminal48.b ℓ) + Centre45.price ℓ (d^350) ≤ _
  linarith

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ} (H : Frame G L ℓ K) (x : V)

lemma split (F : LState G L → ℝ) :
    part F (fun s => Frame45.short L ℓ s x) ≤ part F (many G L ℓ) +
      part F (Terminal48.terminal G L ℓ x) + part F (Centre48.J G L ℓ x) := by
  simp only [part, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h₁ := ind_nonneg (many G L ℓ s)
  have h₂ := ind_nonneg (Terminal48.terminal G L ℓ x s)
  have h₃ := ind_nonneg (Centre48.J G L ℓ x s)
  by_cases h : Frame45.short L ℓ s x
  · rw [ind_pos h]
    by_cases ht : many G L ℓ s
    · rw [ind_pos ht]; linarith
    by_cases hR : Centre45.region G L ℓ x s
    · rw [ind_pos (show Centre48.J G L ℓ x s from ⟨ht,hR⟩)]; linarith
    · rw [ind_pos (show Terminal48.terminal G L ℓ x s from ⟨h,hR⟩)]; linarith
  · rw [ind_neg h]; linarith

/-- The integrated estimate for a finite graph. The selected centres N and
their bounds W are deterministic. Taking N empty requires no comparison. -/
theorem weighted (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ)
    (hW : ∀ z ∈ N, 0 ≤ W z)
    (henv : ∀ z ∈ N, ∀ s, Centre48.J G L ℓ x s → Centre48.m H x z s ≤ W z) :
    part F (fun s => Frame45.short L ℓ s x) ≤
      part F (many G L ℓ) + (1/32) * normSq F +
      2 * condVar (Terminal48.first G L ℓ x) F + Terminal48.walkError H x F +
      Centre48.error H x F N W := by
  have ht := Terminal48.bound H x F
  have hc := Centre48.bound H x hn hb he F N W hW henv
  have hs := mul_le_mul_of_nonneg_right (small H.min) (normSq_nn F)
  linarith only [split (ℓ := ℓ) x F, ht, hc, hs]

end Sweep48
#print axioms Sweep48.small
#print axioms Sweep48.weighted
