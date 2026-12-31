module
public import SecantMix

@[expose] public section

/-! Paper B, §20. Pointwise relative accuracy after a warm-up.
A gap bound for the rate-weighted generator is an input. The heat-bath
step is the uniform average of conditional projections. The L² estimate
keeps the gap exponent (without losing a factor of two) by comparing
projected products before summing over sites. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Flags.Secant.Walk.Accuracy
open Chain

variable {Ω T V : Type*} [Fintype Ω] [Fintype V] [Nonempty V]
  {p f g : Ω → ℝ} {X : V → Update Ω T} {c : ℝ}

/-- A Poincaré bound for the rate-weighted generator, with site rates
on the unnormalised time scale. -/
def gap (p : Ω → ℝ) (X : V → Update Ω T) (c : ℝ) : Prop :=
  ∀ f, tot p f = 0 → c * mass p f ≤ pair p f (gen p X univ f)

lemma zero_step (hp : ∀ i, 0 < p i) (hf : tot p f = 0) :
    tot p (step p X f) = 0 := by
  have h := step_symmetric p X f (fun _ => 1)
  rw [step_one hp X] at h
  simpa only [pair, mul_one, tot] using h.trans (by simpa [pair, tot] using hf)

omit [Fintype V] [Nonempty V] in
lemma projected (hp : ∀ i, 0 < p i) (Y : Update Ω T) (f g : Ω → ℝ) :
    pair p (Y.avg p f) g = pair p (Y.avg p f) (Y.avg p g) := by
  have h := Y.centre p hp g (Y.avg p f) (fun _ _ he => Y.same p he f)
  simp only [mul_sub, sum_sub_distrib] at h
  exact sub_eq_zero.mp h

lemma mixed (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (f g : Ω → ℝ) :
    (Fintype.card V : ℝ) * pair p (step p X f) g =
      ∑ x, pair p ((X x).avg p f) ((X x).avg p g) := by
  simp_rw [← projected hp]
  rw [← pair_sum_l]
  simp only [pair, step, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := (n_pos V).ne'
  field_simp

lemma projected_bound (hp : ∀ i, 0 < p i)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1) (hgap : gap p X c)
    (hf : tot p f = 0) :
    (∑ x, mass p ((X x).avg p f)) ≤
      (Fintype.card V : ℝ) * exp (-c / Fintype.card V) * mass p f := by
  have he : (∑ x, mass p ((X x).avg p f)) + localVariance p X f =
      (Fintype.card V : ℝ) * mass p f := by
    simp only [localVariance, ← sum_add_distrib, projection hp, sum_const,
      card_univ, nsmul_eq_mul]
  have hi := mul_le_mul_of_nonneg_left (add_one_le_exp (-c / Fintype.card V)) (n_pos V).le
  rw [mul_add, mul_div_cancel₀ _ (n_pos V).ne'] at hi
  linarith only [he, (hgap f hf).trans (drop_rates hp hr f),
    mul_le_mul_of_nonneg_right hi (mass_nn p hp f)]

omit [Fintype V] [Nonempty V] in
lemma polarized (hp : ∀ i, 0 < p i) (r : ℝ) (f g : Ω → ℝ) :
    2*r*pair p f g ≤ r^2*mass p f + mass p g := by
  simp only [pair, mass, tot, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_nonneg (hp i).le (sq_nonneg (r*f i - g i))]

lemma contract (hp : ∀ i, 0 < p i)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1) (hgap : gap p X c)
    (hf : tot p f = 0) :
    mass p (step p X f) ≤ exp (-c / Fintype.card V)^2 * mass p f := by
  let r := exp (-c / Fintype.card V)
  let g := step p X f
  have h := sum_le_sum (s := univ) fun x _ =>
    polarized hp r ((X x).avg p f) ((X x).avg p g)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mixed hp] at h
  have hid : pair p (step p X f) g = mass p g := pair_self p g
  rw [hid] at h
  have hf' := mul_le_mul_of_nonneg_left (projected_bound hp hr hgap hf) (sq_nonneg r)
  have hg' := projected_bound hp hr hgap (zero_step (X := X) hp hf)
  have hpos : 0 < (Fintype.card V : ℝ) * r := mul_pos (n_pos V) (exp_pos _)
  apply le_of_mul_le_mul_left _ hpos
  dsimp [g, r] at h hf' ⊢
  linarith only [h,hf',hg']

lemma iterate_contract (hp : ∀ i, 0 < p i)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1) (hgap : gap p X c)
    (hf : tot p f = 0) (j : ℕ) :
    tot p ((step p X)^[j] f) = 0 ∧
    mass p ((step p X)^[j] f) ≤ exp (-c * (j:ℝ) / Fintype.card V)^2 * mass p f := by
  induction j with
  | zero => simp [hf]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨zero_step hp ih.1, (contract hp hr hgap ih.1).trans ?_⟩
    rw [Nat.cast_succ, show -c * ((j : ℝ) + 1) / Fintype.card V =
      -c / Fintype.card V + -c * j / Fintype.card V by ring, exp_add, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)

lemma iterate_centre (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (g : Ω → ℝ) (j : ℕ) :
    (step p X)^[j] (fun i => g i - 1) = fun i => (step p X)^[j] g i - 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ j g]
    ext i
    have he := congrFun (step_one hp X) i
    simp only [step, Update.avg, mul_sub, sum_sub_distrib, sub_div] at he ⊢
    rw [he]

omit [Fintype V] [Nonempty V] in
lemma centre_pair (hs : ∑ i, p i = 1) (hf : density p f) (hg : density p g) :
    pair p f g - 1 = pair p (fun i => f i - 1) (fun i => g i - 1) := by
  have h : pair p (fun i => f i - 1) (fun i => g i - 1) =
      pair p f g - tot p f - tot p g + ∑ i, p i := by
    simp only [pair, tot, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h, hf.2, hg.2, hs]
  ring

omit [Fintype V] [Nonempty V] in
lemma centred_small (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hf : density p f)
    (h : ∀ i, |f i - 1| ≤ 1/2) :
    tot p (fun i => f i - 1) = 0 ∧ mass p (fun i => f i - 1) ≤ 1/4 := by
  constructor
  · simp only [tot, mul_sub, mul_one, sum_sub_distrib, hs]
    exact sub_eq_zero.mpr hf.2
  · calc
      _ ≤ ∑ i, p i * (1/4) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le
        have hb := sq_le_sq.mpr (show |f i - 1| ≤ |(1:ℝ)/2| by
          rw [abs_of_pos (by norm_num : 0 < (1:ℝ)/2)]
          exact h i)
        linarith only [hb]
      _ = _ := by rw [← sum_mul, hs, one_mul]

omit [Fintype V] [Nonempty V] in
lemma pair_bound (hp : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r)
    (hf : mass p f ≤ 1/4) (hg : mass p g ≤ r^2 * (1/4)) :
    |pair p f g| ≤ r / 4 := by
  have hx := mul_le_mul_of_nonneg_left hf (sq_nonneg r)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hr
    have hy := polarized hp (-r) f g
    linarith only [hy,hx,hg]
  · apply le_of_mul_le_mul_left _ hr
    linarith only [polarized hp r f g,hx,hg]

/-- The relative error at 2k+j is bounded by a quarter times the
exponential gap factor for j steps. No degree factor is lost in the exponent. -/
theorem improve (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1) (hgap : gap p X c)
    {k : ℕ} (warm : ∀ x y, |transition p X k x y / p y - 1| ≤ 1/2)
    (j : ℕ) (x y : Ω) :
    |transition p X (k+k+j) x y / p y - 1| ≤ exp (-c * (j:ℝ) / Fintype.card V) / 4 := by
  have h (z : Ω) := centred_small hp hs (many_density hp X (point_density hp z) k)
    (fun i => by rw [← relative]; exact warm i z)
  have hy := (iterate_contract hp hr hgap (h y).1 j).2
  rw [iterate_centre hp] at hy
  have hh := hy.trans (mul_le_mul_of_nonneg_left (h y).2 (sq_nonneg _))
  rw [relative, Nat.add_assoc, Nat.add_comm k j, Function.iterate_add_apply,
    ← point_pair hp x ((step p X)^[k] ((step p X)^[j+k] (point p y))), ← many_symm,
    centre_pair hs (many_density hp X (point_density hp x) k)
      (many_density hp X (point_density hp y) (j+k)), Function.iterate_add_apply]
  exact pair_bound hp (exp_pos _) (h x).2 hh

/-- Sufficient additional time in terms of log(1/η). -/
theorem additional_time (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1) (hgap : gap p X c) (hc : 0 < c)
    {k : ℕ} (warm : ∀ x y, |transition p X k x y / p y - 1| ≤ 1/2)
    {η : ℝ} (he : 0 < η) {j t : ℕ}
    (hj : Fintype.card V * log (1/η) / c ≤ (j : ℝ))
    (ht : k+k+j ≤ t) (x y : Ω) :
    |transition p X t x y / p y - 1| ≤ η := by
  have hi : exp (-c * (j:ℝ) / Fintype.card V) ≤ η := by
    rw [← le_log_iff_exp_le he, div_le_iff₀ (n_pos V)]
    rw [one_div, log_inv, div_le_iff₀ hc] at hj
    linarith only [hj]
  have hh (i : Ω) : |(step p X)^[k+k+j] (point p y) i - 1| ≤ η := by
    rw [← relative]
    exact (improve hp hs hr hgap warm j i y).trans (by linarith only [hi, he])
  rw [relative, ← Nat.sub_add_cancel ht, Function.iterate_add_apply]
  exact more_steps hp hh _ X _

/-- Combining the existing discrete-time log-Sobolev theorem at accuracy 1/2
with the gap estimate. The bound uses 4k+j updates, where k depends on
the entropy coefficient and j depends only on the gap and desired accuracy. -/
theorem from_entropy_and_gap (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1) (hgap : gap p X c) (hc : 0 < c)
    {B C : ℝ} (hC : 0 < C) (hl : ∀ f, entropy p f ≤ C * localVariance p X f)
    (hB : 0 < B) (hatom : ∀ i, exp (-B) ≤ p i)
    {η : ℝ} (he : 0 < η) {k j t : ℕ}
    (hk : C * Fintype.card V * log (B / log (1 + 1/2)) ≤ (k:ℝ))
    (hj : Fintype.card V * log (1/η) / c ≤ (j : ℝ))
    (ht : 4*k+j ≤ t) (x y : Ω) :
    |transition p X t x y / p y - 1| ≤ η := by
  have warm := pointwise hp hs hC hl hB hatom (by norm_num : (0:ℝ) < 1/2) hk
    (le_refl (k+k))
  exact additional_time hp hs hr hgap hc warm he hj (by omega) x y

#print axioms contract
#print axioms improve
#print axioms additional_time
#print axioms from_entropy_and_gap

end Flags.Secant.Walk.Accuracy
