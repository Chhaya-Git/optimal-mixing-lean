module
public import SecantGraph

@[expose] public section

/-! Discrete time. The transition operator is the average of the conditional
    means. The density after a step has the same mean and its second moment
    drops by at least the average conditional variance. -/

noncomputable section
open Real
open scoped Classical
namespace Flags.Secant.Walk
open Chain

variable {Ω T V : Type*} [Fintype Ω] [Fintype V]
variable {p f g : Ω → ℝ} {X : V → Update Ω T}

def density (p f : Ω → ℝ) := (∀ i, 0 ≤ f i) ∧ tot p f = 1

def step (p : Ω → ℝ) (X : V → Update Ω T) (f : Ω → ℝ) (i : Ω) :=
  (∑ x, (X x).avg p f i) / (Fintype.card V : ℝ)

lemma step_symmetric (p : Ω → ℝ) (X : V → Update Ω T) (f g : Ω → ℝ) :
    pair p (step p X f) g = pair p f (step p X g) := by
  have hl : pair p (step p X f) g =
      (Fintype.card V : ℝ)⁻¹ * ∑ x, pair p ((X x).avg p f) g := by
    rw [← pair_sum_l]
    simp only [pair, step, Finset.sum_apply, Finset.mul_sum, div_eq_mul_inv]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hl]
  simp_rw [Update.avg_symm]
  rw [← pair_sum_r]
  simp only [pair, step, Finset.sum_apply, Finset.mul_sum, div_eq_mul_inv]
  exact Finset.sum_congr rfl fun i _ => by simp only [← Finset.mul_sum]; ring

variable [Nonempty V]

lemma n_pos (V : Type*) [Fintype V] [Nonempty V] : 0 < (Fintype.card V : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma step_one (hp : ∀ i, 0 < p i) (X : V → Update Ω T) :
    step p X (fun _ => 1) = fun _ => 1 := by
  ext i
  unfold step
  have hh (x : V) : (X x).avg p (fun _ => 1) i = 1 :=
    (X x).fixed p hp (fun _ => 1) (by intros; rfl) i
  simp [hh, (n_pos V).ne']

lemma step_density (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (hf : density p f) :
    density p (step p X f) := by
  constructor
  · intro i
    refine div_nonneg (Finset.sum_nonneg fun x _ => ?_) (n_pos V).le
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hf.1 j)
    apply div_nonneg _ ((X x).denom_pos p hp i).le
    split
    · exact (hp j).le
    · exact le_rfl
  · have he := step_symmetric p X f (fun _ => 1)
    rw [step_one hp X] at he
    rw [← hf.2]
    simpa only [pair, mul_one, tot] using he

lemma mean_square (a : V → ℝ) :
    (Fintype.card V : ℝ) * ((∑ x, a x) / (Fintype.card V : ℝ))^2 ≤ ∑ x, a x ^ 2 := by
  let z := (∑ x, a x) / (Fintype.card V : ℝ)
  have he : ∑ x, a x = (Fintype.card V : ℝ) * z :=
    (mul_div_cancel₀ _ (n_pos V).ne').symm
  have ha := Finset.sum_nonneg (s := Finset.univ) fun x _ => sq_nonneg (a x - z)
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he] at ha
  change (Fintype.card V : ℝ) * z ^ 2 ≤ _
  linarith

omit [Fintype V] [Nonempty V] in
lemma projection (hp : ∀ i, 0 < p i) (Y : Update Ω T) (f : Ω → ℝ) :
    mass p (Y.avg p f) + (∑ i, p i * (f i - Y.avg p f i)^2) = mass p f := by
  have h := Y.centre p hp f (Y.avg p f) (fun _ _ e => Y.same p e f)
  rw [← sub_eq_zero, ← (show (-2) * ∑ i, p i * (Y.avg p f i * (f i - Y.avg p f i)) = 0
    by rw [h, mul_zero])]
  unfold mass tot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma loss (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (f : Ω → ℝ) :
    (Fintype.card V : ℝ) * mass p (step p X f) + localVariance p X f ≤
       (Fintype.card V : ℝ) * mass p f := by
  have h : (Fintype.card V : ℝ) * mass p (step p X f) ≤ ∑ x, mass p ((X x).avg p f) := by
    unfold mass tot
    rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := V))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (mean_square (fun x => (X x).avg p f i)) (hp i).le
  apply le_trans (add_le_add_left h _)
  simp only [localVariance, ← Finset.sum_add_distrib, projection hp,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl]

lemma mass_one (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hf : density p f) :
    1 ≤ mass p f := by
  have he : mass p (fun i => f i - 1) = mass p f - 2 * tot p f + ∑ i, p i := by
    simp only [mass, tot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hf.2, hs] at he
  linarith only [he, mass_nn p hp (fun i => f i - 1)]

private lemma scalar_lower (x m : ℝ) (hx : 0 ≤ x) (hm : 0 < m) :
    2 * log m * x^2 ≤ plog (x^2) + 2 * (m*x - x^2) := by
  rcases hx.eq_or_lt with he | he
  · simp [← he, plog]
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hm he)) (sq_nonneg x)
  rw [log_div hm.ne' he.ne', mul_sub, mul_sub, show x^2 * (m/x) = m*x by field_simp] at h
  unfold plog
  rw [log_pow, Nat.cast_ofNat]
  linarith

/-- A density with second moment m has square entropy at least m log m. -/
lemma entropy_lower (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hf : density p f) :
    mass p f * log (mass p f) ≤ entropy p f := by
  let m := mass p f
  have hm : 0 < m := zero_lt_one.trans_le (mass_one hp hs hf)
  have hi : 2 * log m * mass p f ≤ (∑ i, p i * plog (f i ^ 2)) +
      2 * (m * tot p f - mass p f) := by
    simp only [mass, tot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (scalar_lower _ m (hf.1 i) hm) (hp i).le]
  rw [hf.2, mul_one] at hi
  change _ ≤ (∑ i, p i * plog (f i ^ 2)) - mass p f * log (mass p f)
  dsimp [m] at hi
  linarith

#print axioms loss
#print axioms entropy_lower
end Flags.Secant.Walk
