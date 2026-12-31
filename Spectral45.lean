module
public import Centre45

@[expose] public section

/-! A nonnegative bilinear mixing estimate, stable under edge deletion,
controls the square norm of the weighted boundary matrix. -/
noncomputable section
open Real Finset PaperB Boundary44
open scoped Classical

namespace Spectral45
variable {V : Type*} [Fintype V] (G : Network V)

def expansion (G : Network V) (d : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
    ∑ x, (∑ y ∈ G.nb x, f y)^2 ≤
      100 * d * (∑ x, (f x)^2) + d^2 / (Fintype.card V : ℝ) * (∑ y, f y)^2

def bilinear (G : Network V) (d : ℝ) : Prop :=
  ∀ f g : V → ℝ, (∀ v, 0 ≤ f v) → (∀ v, 0 ≤ g v) →
    (∑ x, g x * ∑ y ∈ G.nb x, f y) ≤
      10 * Real.sqrt d * Real.sqrt (∑ x, (f x)^2) * Real.sqrt (∑ x, (g x)^2) +
        d / (Fintype.card V : ℝ) * (∑ x, f x) * (∑ y, g y)

lemma expansion_mono {G H : Network V} {d : ℝ} (h : ∀ y, H.nb y ⊆ G.nb y)
    (he : expansion G d) : expansion H d := by
  intro f hf
  refine le_trans (sum_le_sum fun x _ => pow_le_pow_left₀ (sum_nonneg fun y _ => hf y)
    (sum_le_sum_of_subset_of_nonneg (h x) fun y _ _ => hf y) 2) (he f hf)

lemma bilinear_mono {G H : Network V} {d : ℝ} (h : ∀ y, H.nb y ⊆ G.nb y)
    (he : bilinear G d) : bilinear H d := by
  intro f g hf hg
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (h x) fun y _ _ => hf y) (hg x)) (he f g hf hg)

private def mag (f : V → ℝ) : ℝ := Real.sqrt (∑ x, (f x)^2)

private lemma mag_nonneg (f : V → ℝ) : 0 ≤ mag f := Real.sqrt_nonneg _

private lemma mag_sq (f : V → ℝ) : (mag f)^2 = ∑ x, (f x)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

private def wt (w f : V → ℝ) (x : V) : ℝ := w x * |f x|

private lemma mag_wt (w f : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ 1) :
    mag (wt w f) ≤ mag f := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun x _ => ?_
  rw [wt, ← sq_abs (f x)]
  exact pow_le_pow_left₀ (mul_nonneg (hw x) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) (hw' x)) 2

private lemma sum_wt (w f : V → ℝ) : (∑ x, wt w f x) ≤ mag w * mag f := by
  apply le_of_sq_le_sq _ (mul_nonneg (mag_nonneg _) (mag_nonneg _))
  rw [mul_pow, mag_sq, mag_sq]
  simpa only [wt, sq_abs] using sum_mul_sq_le_sq_mul_sq univ w (fun x => |f x|)

private lemma pair (T : V → Prop) (D β : ℝ) (hD : 0 < D) (hβ : 0 ≤ β)
    (f g : V → ℝ) :
    (∑ x, g x * ∑ y, Lw G.nb T D β x y * f y) ≤
      8 / D * ∑ x, wt (tw T β) g x * ∑ y ∈ G.nb x, wt (tw T β) f y := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← Fintype.sum_ite_mem (G.nb x) (wt (tw T β) f)]
  simp only [mul_sum]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ G.nb x
  · have hp : 0 ≤ 8 / D * (tw T β x * tw T β y) :=
      mul_nonneg (by positivity) (mul_nonneg (tw_nonneg T hβ _) (tw_nonneg T hβ _))
    simp only [Lw, wt, hy, ite_true, mul_one]
    calc
      _ = 8 / D * (tw T β x * tw T β y) * (g x * f y) := by ring
      _ ≤ 8 / D * (tw T β x * tw T β y) * |g x * f y| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hp
      _ = _ := by rw [abs_mul]; ring
  · simp [Lw, hy]

/-- Cost of the rank-one term, paying the squared weights on both sides. -/
private lemma cost (T : V → Prop) (d D : ℝ) (hd : 2 ≤ d) (hD : 0 < D)
    (hbig : 10^6 * d ≤ D^2)
    (hs : 100 * d * ((univ.filter T).card : ℝ) ≤ D * Fintype.card V) :
    d / (Fintype.card V : ℝ) * (mag (tw T ((d^3)⁻¹)))^2 ≤ D / 50 := by
  have hpos : 0 < d := by linarith
  have h1 : 1 ≤ d := by linarith
  have hlarge : 100 ≤ D := by nlinarith
  have hp : ∀ x, d * tw T ((d^3)⁻¹) x ^ 2 ≤ d * (if T x then 1 else 0) + 1 := by
    intro x
    by_cases hx : T x
    · simp [tw, hx]
    · simp only [tw, hx, ite_false, mul_zero, zero_add, ← inv_pow, ← pow_mul]
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 * 2 from by decide)
  have hsum := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
      nsmul_eq_mul, mul_one] at hsum
  by_cases hn : (Fintype.card V : ℝ) = 0
  · rw [hn, div_zero, zero_mul]; positivity
  have hn' : 0 < (Fintype.card V : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hn)
  rw [mag_sq, div_mul_eq_mul_div, div_le_iff₀ hn']
  linarith only [hs, hsum, mul_le_mul_of_nonneg_right hlarge hn'.le]

private lemma bound (w : V → ℝ) (d D : ℝ) (hd : 0 < d) (hD : 0 < D)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ 1)
    (hsp : 10 * Real.sqrt d ≤ D / 100)
    (hcost : d / (Fintype.card V : ℝ) * mag w ^ 2 ≤ D / 50)
    (he : bilinear G d) (f g : V → ℝ) :
    8 / D * (∑ x, wt w g x * ∑ y ∈ G.nb x, wt w f y) ≤
      1 / 2 * mag f * mag g := by
  have pos : ∀ u : V → ℝ, ∀ x, 0 ≤ wt w u x :=
    fun u x => mul_nonneg (hw x) (abs_nonneg _)
  have hN : 0 ≤ d / (Fintype.card V : ℝ) := by positivity
  have hf := mag_nonneg f
  have hg := mag_nonneg g
  have hwf := mag_nonneg (wt w f)
  have hwg := mag_nonneg (wt w g)
  have hw0 := mag_nonneg w
  have h1 : 10 * Real.sqrt d * mag (wt w f) * mag (wt w g) ≤ D / 100 * mag f * mag g := by
    gcongr
    · exact mag_wt w f hw hw'
    · exact mag_wt w g hw hw'
  have h2 : d / (Fintype.card V : ℝ) * (∑ x, wt w f x) * (∑ y, wt w g y) ≤
      D / 50 * mag f * mag g := by
    have hsum : 0 ≤ ∑ y, wt w g y := sum_nonneg fun y _ => pos g y
    calc
      _ ≤ d / (Fintype.card V : ℝ) * (mag w * mag f) * (mag w * mag g) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (sum_wt w f) hN) (sum_wt w g) hsum
          (mul_nonneg hN (mul_nonneg hw0 hf))
      _ = d / (Fintype.card V : ℝ) * mag w^2 * mag f * mag g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost hf) hg
  calc
    _ ≤ 8 / D * (D / 100 * mag f * mag g + D / 50 * mag f * mag g) :=
      mul_le_mul_of_nonneg_left ((he _ _ (pos f) (pos g)).trans (add_le_add h1 h2))
        (by positivity)
    _ = 24 / 100 * mag f * mag g := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hf) hg

/-- A squared norm estimate for arbitrary signed vectors, allowing small nonzero
weights off T and using only the nonnegative mixing inequality. -/
theorem contract (T : V → Prop) (d D : ℝ) (hd : 2 ≤ d) (hD : 0 < D)
    (hbig : 10^6 * d ≤ D^2)
    (hs : 100 * d * ((univ.filter T).card : ℝ) ≤ D * Fintype.card V)
    (he : bilinear G d) :
    ∀ f : V → ℝ, 4 * ∑ x, (∑ y, Lw G.nb T D ((d^3)⁻¹) x y * f y)^2 ≤
      ∑ x, (f x)^2 := by
  intro f
  have hd0 : 0 < d := by linarith
  have hsp : 10 * Real.sqrt d ≤ D / 100 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hbig, Real.sq_sqrt hd0.le]
  have hβ : 0 ≤ (d^3)⁻¹ := by positivity
  have hβ' : (d^3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  let g := fun x => ∑ y, Lw G.nb T D ((d^3)⁻¹) x y * f y
  have h : mag g ^ 2 ≤ 1 / 2 * mag f * mag g := by
    rw [mag_sq]
    simp only [sq]
    exact (pair G T D _ hD hβ f g).trans
      (bound G _ d D hd0 hD (tw_nonneg T hβ) (tw_le_one T hβ') hsp
        (cost T d D hd hD hbig hs) he f g)
  have h' : 2 * mag g ≤ mag f := by
    rcases (mag_nonneg g).eq_or_lt with hg | hg
    · rw [← hg, mul_zero]; exact mag_nonneg _
    · apply le_of_mul_le_mul_right _ hg
      linarith only [h]
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (mag_nonneg g)) h' 2
  rw [mul_pow, mag_sq, mag_sq] at hsq
  norm_num at hsq
  exact hsq

end Spectral45

#print axioms Spectral45.contract
#print axioms Spectral45.bilinear_mono
#print axioms Spectral45.expansion_mono
