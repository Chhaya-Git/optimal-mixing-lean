module
public import SecantWalk

@[expose] public section

/-! Pointwise mixing in discrete time by contraction of the logarithm of
    the second moment. The proof uses no continuous-time interpolation. -/
noncomputable section
open Real
open scoped Classical
namespace Flags.Secant.Walk
open Chain

variable {Ω T V : Type*} [Fintype Ω] [Fintype V] [Nonempty V]
variable {p f g : Ω → ℝ} {X : V → Update Ω T} {B C : ℝ}

private lemma relax {r m z : ℝ} (hr : 0 < r) (hm : 1 ≤ m) (hz : 0 < z)
    (h : m * log m ≤ r * (m-z)) : log z ≤ exp (-1/r) * log m := by
  have hpos : 0 < m := zero_lt_one.trans_le hm
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hz hpos)) hpos.le
  rw [log_div hz.ne' hpos.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hpos.ne'] at he
  have h₂ : r * log z ≤ (r-1) * log m := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [h,mul_le_mul_of_nonneg_left he hr.le]
  apply le_of_mul_le_mul_left _ hr
  refine h₂.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hm)
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-1/r)) hr.le
  rw [mul_add, mul_div_cancel₀ _ hr.ne'] at hi
  linarith

lemma one_step (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : 0 < C) (hl : ∀ f, entropy p f ≤ C * localVariance p X f)
    (hf : density p f) :
    log (mass p (step p X f)) ≤ exp (-1 / (C * Fintype.card V)) * log (mass p f) := by
  apply relax (mul_pos hc (n_pos V)) (mass_one hp hs hf)
    (zero_lt_one.trans_le (mass_one hp hs (step_density hp X hf)))
  linarith only [entropy_lower hp hs hf, hl f,
    mul_le_mul_of_nonneg_left (loss hp X f) hc.le]

lemma many_density (hp : ∀ i, 0 < p i) (X : V → Update Ω T)
    (hf : density p f) (k : ℕ) : density p ((step p X)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_density hp X ih

lemma many_steps (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : 0 < C) (hl : ∀ f, entropy p f ≤ C * localVariance p X f)
    (hf : density p f) (k : ℕ) :
    log (mass p ((step p X)^[k] f)) ≤ exp (-(k:ℝ) / (C * Fintype.card V)) * log (mass p f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (one_step hp hs hc hl (many_density hp X hf k)).trans ?_
    rw [Nat.cast_succ, show -(↑k+1) / (C * Fintype.card V) =
      -1 / (C * Fintype.card V) + -↑k / (C * Fintype.card V) by ring, exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le

omit [Nonempty V] in
lemma many_symm (p : Ω → ℝ) (X : V → Update Ω T) (k : ℕ) (f g : Ω → ℝ) :
    pair p ((step p X)^[k] f) g = pair p f ((step p X)^[k] g) := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', step_symmetric, ih, Function.iterate_succ_apply]

lemma pair_close (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hf : density p f) (hg : density p g) {ε : ℝ}
    (hm : mass p f ≤ 1+ε) (hn : mass p g ≤ 1+ε) : |pair p f g - 1| ≤ ε := by
  have h₁ : mass p (fun i => f i - g i) =
      mass p f + mass p g - 2 * pair p f g := by
    simp only [mass, tot, pair, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₂ : mass p (fun i => f i + g i - 2) = mass p f + mass p g + 2 * pair p f g -
      4 * (tot p f + tot p g) + 4 * ∑ i, p i := by
    simp only [mass, tot, pair, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hf.2, hg.2, hs] at h₂
  rw [abs_le]
  constructor
  · linarith only [h₂,hm,hn,mass_nn p hp (fun i => f i + g i - 2)]
  · linarith only [h₁,hm,hn,mass_nn p hp (fun i => f i - g i)]

/-- Density of a deterministic start with respect to p. -/
def point (p : Ω → ℝ) (x i : Ω) := if x = i then (p x)⁻¹ else 0

lemma point_density (hp : ∀ i, 0 < p i) (x : Ω) : density p (point p x) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold point
    split
    · exact (inv_pos.mpr (hp x)).le
    · exact le_rfl
  · simp [tot, point, (hp x).ne', mul_ite]

lemma point_mass (hp : ∀ i, 0 < p i) (x : Ω) : mass p (point p x) = (p x)⁻¹ := by
  unfold mass tot
  rw [Finset.sum_eq_single x]
  · simp only [point, ite_true]
    have hh := (hp x).ne'
    field_simp
  · intro y _ hy
    simp [point, Ne.symm hy]
  · simp

lemma point_pair (hp : ∀ i, 0 < p i) (x : Ω) (f : Ω → ℝ) :
    pair p (point p x) f = f x := by
  unfold pair
  rw [Finset.sum_eq_single x]
  · simp [point, (hp x).ne']
  · intro y _ hy
    simp [point, Ne.symm hy]
  · simp

lemma even_time (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : 0 < C) (hl : ∀ f, entropy p f ≤ C * localVariance p X f)
    (hatom : ∀ i, exp (-B) ≤ p i)
    (k : ℕ) (x y : Ω) :
    |(step p X)^[k+k] (point p y) x - 1| ≤
      exp (B * exp (-(k:ℝ)/(C * Fintype.card V))) - 1 := by
  have hh (z : Ω) : mass p ((step p X)^[k] (point p z)) ≤
      1 + (exp (B * exp (-(k:ℝ)/(C * Fintype.card V))) - 1) := by
    rw [add_sub_cancel, ← log_le_iff_le_exp (zero_lt_one.trans_le
      (mass_one hp hs (many_density hp X (point_density hp z) k)))]
    have hb := Real.log_le_log (exp_pos _) (hatom z)
    rw [Real.log_exp] at hb
    refine (many_steps hp hs hc hl (point_density hp z) k).trans ?_
    rw [point_mass hp, log_inv, mul_comm B]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith
  rw [Function.iterate_add_apply, ← point_pair hp x ((step p X)^[k] ((step p X)^[k] (point p y))), ← many_symm]
  exact pair_close hp hs (many_density hp X (point_density hp x) k)
    (many_density hp X (point_density hp y) k) (hh x) (hh y)

omit [Nonempty V] in
lemma iterate_scale (p : Ω → ℝ) (X : V → Update Ω T) (f : Ω → ℝ) (a : ℝ) (k : ℕ) :
    (step p X)^[k] (fun i => a * f i) = fun i => a * (step p X)^[k] f i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ k f]
    ext i
    simp only [step, Update.avg, mul_left_comm _ a, ← Finset.mul_sum, mul_div_assoc]

/-- Probability of reaching y from x in k updates. -/
def transition (p : Ω → ℝ) (X : V → Update Ω T) (k : ℕ) (x y : Ω) :=
  (step p X)^[k] (fun i => if y = i then 1 else 0) x

omit [Nonempty V] in
lemma relative (p : Ω → ℝ) (X : V → Update Ω T) (k : ℕ) (x y : Ω) :
    transition p X k x y / p y = (step p X)^[k] (point p y) x := by
  have he : point p y = fun i => (p y)⁻¹ * (if y = i then 1 else 0) := by
    ext i
    simp [point, mul_ite]
  rw [he, iterate_scale, div_eq_inv_mul]
  rfl

lemma time_bound {r η : ℝ} {k : ℕ} (hr : 0 < r) (hb : 0 < B) (he : 0 < η)
    (hk : r * log (B / log (1+η)) ≤ (k:ℝ)) :
    exp (B * exp (-(k:ℝ)/r)) - 1 ≤ η := by
  have ht : 0 < log (1+η) := Real.log_pos (by linarith)
  have hi : B / log (1+η) ≤ exp ((k:ℝ)/r) := by
    apply (log_le_iff_le_exp (div_pos hb ht)).mp
    rwa [le_div_iff₀ hr, mul_comm]
  rw [sub_le_iff_le_add, add_comm η, ← le_log_iff_exp_le (by linarith : 0 < 1+η),
    neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm]
  exact (div_le_iff₀ ht).mp hi

/-- Uniform relative error cannot increase in any additional updates. -/
lemma more_steps {η : ℝ} (hp : ∀ i, 0 < p i)
    (hf : ∀ i, |f i - 1| ≤ η) (k : ℕ) (X : V → Update Ω T) :
    ∀ i, |(step p X)^[k] f i - 1| ≤ η := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    let z := (step p X)^[k] f
    have hmono (i : Ω) (u w : Ω → ℝ) (h : ∀ j, u j ≤ w j) :
        step p X u i ≤ step p X w i := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (n_pos V).le
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) ?_
      apply div_nonneg _ ((X x).denom_pos p hp i).le
      split
      · exact (hp j).le
      · exact le_rfl
    have hconst (i : Ω) (a : ℝ) : step p X (fun _ => a) i = a := by
      have ha (x : V) : (X x).avg p (fun _ => a) i = a :=
        (X x).fixed p hp _ (by intros; rfl) i
      simp [step, ha, (n_pos V).ne']
    intro i
    rw [Function.iterate_succ_apply', abs_le]
    have hl := hmono i (fun _ => 1-η) z (fun j => by
      change 1 - η ≤ (step p X)^[k] f j
      linarith only [(abs_le.mp (ih j)).1])
    have hr := hmono i z (fun _ => 1+η) (fun j => by
      change (step p X)^[k] f j ≤ 1 + η
      linarith only [(abs_le.mp (ih j)).2])
    rw [hconst] at hl hr
    change -η ≤ step p X z i - 1 ∧ step p X z i - 1 ≤ η
    constructor <;> linarith

theorem pointwise (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hc : 0 < C) (hl : ∀ f, entropy p f ≤ C * localVariance p X f)
    (hb : 0 < B) (hatom : ∀ i, exp (-B) ≤ p i)
    {η : ℝ} (he : 0 < η) {k t : ℕ}
    (hk : C * Fintype.card V * log (B / log (1+η)) ≤ (k:ℝ))
    (ht : k+k ≤ t) (x y : Ω) :
    |transition p X t x y / p y - 1| ≤ η := by
  have hh (i) := (even_time hp hs hc hl hatom k i y).trans
    (time_bound (mul_pos hc (n_pos V)) hb he hk)
  rw [relative, ← Nat.sub_add_cancel ht, Function.iterate_add_apply]
  exact more_steps hp hh _ X _

#print axioms pointwise
end Flags.Secant.Walk
