module
public import SecantGraph

@[expose] public section

/-!
# Entropy tensorisation and the discrete heat bath

The same positive finite weights are used throughout. The density need
not be normalised for tensorisation or one-step entropy contraction.
-/

noncomputable section
open Real
open scoped Classical
namespace Flags.Secant

variable {Ω T V : Type*} [Fintype Ω] {p f g : Ω → ℝ}

/-- A scalar comparison between the square-root distance and the entropy
remainder. It includes a vanishing first argument. -/
lemma sqrt_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b) :
    (√a - √b)^2 ≤ plog a - plog b - (1 + log b) * (a-b) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, sqrt_zero, zero_sub, neg_sq, sq_sqrt hb]
    unfold plog
    linarith
  have ht := young_log ha (mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b))
    (fun h' => mul_pos (sqrt_pos.mpr h') (sqrt_pos.mpr (hs h')))
  rw [log_mul (sqrt_pos.mpr h).ne' (sqrt_pos.mpr (hs h)).ne',
    log_sqrt ha, log_sqrt hb] at ht
  unfold plog at *
  linarith only [ht, sq_sqrt ha, sq_sqrt hb]

namespace Update
variable (Y : Update Ω T)

lemma w_nn (hp : ∀ i, 0 < p i) (i j : Ω) : 0 ≤ Y.w p i j := by
  unfold w
  apply div_nonneg _ (Y.denom_pos p hp i).le
  split
  · exact (hp j).le
  · exact le_rfl

lemma avg_nn (hp : ∀ i, 0 < p i) (hg : ∀ i, 0 ≤ g i) (i : Ω) : 0 ≤ Y.avg p g i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Y.w_nn hp i j) (hg j)

lemma avg_pos (hp : ∀ i, 0 < p i) (hg : ∀ i, 0 ≤ g i) (i : Ω) (hi : 0 < g i) :
    0 < Y.avg p g i := by
  refine Finset.sum_pos' (fun j _ => mul_nonneg (Y.w_nn hp i j) (hg j))
    ⟨i, Finset.mem_univ _, mul_pos ?_ hi⟩
  simpa only [w, ↓reduceIte] using div_pos (hp i) (Y.denom_pos p hp i)

lemma tot_avg (hp : ∀ i, 0 < p i) (g : Ω → ℝ) : tot p (Y.avg p g) = tot p g := by
  have h := Y.centre p hp g (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul, mul_sub, Finset.sum_sub_distrib] at h
  exact (sub_eq_zero.mp h).symm

lemma variance_min (hp : ∀ i, 0 < p i) (f k : Ω → ℝ)
    (hk : ∀ i j, Y.label i = Y.label j → k i = k j) :
    (∑ i, p i * (f i - Y.avg p f i)^2) ≤ ∑ i, p i * (f i - k i)^2 := by
  have hh := Y.centre p hp f (fun i => 2*(Y.avg p f i - k i))
    (by intro i j h; rw [Y.same p h f, hk i j h])
  rw [← add_zero (∑ i, p i * (f i - Y.avg p f i)^2), ← hh, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp i).le
  linarith only [sq_nonneg (Y.avg p f i - k i)]

theorem variance_le_loss (hp : ∀ i, 0 < p i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, p i * (√(g i) - Y.avg p (fun j => √(g j)) i)^2) ≤ ent p g - ent p (Y.avg p g) := by
  refine (Y.variance_min hp (fun i => √(g i)) (fun i => √(Y.avg p g i))
    (by intro i j h; rw [Y.same p h g])).trans ?_
  have hz := Y.centre p hp g (fun i => 1 + log (Y.avg p g i))
    (by intro i j h; rw [Y.same p h g])
  unfold ent
  rw [Y.tot_avg hp, sub_sub_sub_cancel_right, ← sub_zero (_ - _), ← hz,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sqrt_cost (hg i) (Y.avg_nn hp hg i) (Y.avg_pos hp hg i)) (hp i).le

/-- Entropy of g in the one-site law, as a function of its exterior. -/
def conditionalEnt (p g : Ω → ℝ) (i : Ω) :=
  Y.avg p (fun j => plog (g j)) i - plog (Y.avg p g i)

/-- The entropy lost by one conditional redraw is the mean entropy of g
on the conditional fibres. -/
lemma loss_eq_conditional (hp : ∀ i, 0 < p i) (g : Ω → ℝ) :
    ent p g - ent p (Y.avg p g) = tot p (Y.conditionalEnt p g) := by
  unfold ent
  rw [Y.tot_avg hp, sub_sub_sub_cancel_right]
  change tot p (fun i => plog (g i)) - _ = _
  rw [← Y.tot_avg hp]
  simp only [tot, conditionalEnt, mul_sub, Finset.sum_sub_distrib]

/-- Equivalently, the loss is the relative entropy against the updated
density when g has unit mass. The weighted formula holds at any mass. -/
lemma loss_eq_relative (hp : ∀ i, 0 < p i) (hg : ∀ i, 0 ≤ g i) :
    ent p g - ent p (Y.avg p g) = ∑ i, p i * (g i * log (g i / Y.avg p g i)) := by
  have hz := Y.centre p hp g (fun i => log (Y.avg p g i))
    (by intro i j h; rw [Y.same p h g])
  unfold ent
  rw [Y.tot_avg hp, sub_sub_sub_cancel_right, ← sub_zero (_ - _), ← hz,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold plog
  rcases (hg i).eq_or_lt with h | h
  · rw [← h]
    ring
  rw [log_div h.ne' (Y.avg_pos hp hg i h).ne']
  ring

end Update

namespace Chain
variable [Fintype V] {X : V → Update Ω T} {C : ℝ}

/-- A logarithmic Sobolev inequality gives approximate entropy tensorisation
with the same coefficient. -/
theorem tensorisation (hp : ∀ i, 0 < p i) (hC : 0 ≤ C)
    (hls : ∀ f, entropy p f ≤ C * localVariance p X f) (hg : ∀ i, 0 ≤ g i) :
    ent p g ≤ C * ∑ x, (ent p g - ent p ((X x).avg p g)) := by
  have h := hls (fun i => √(g i))
  have he : (fun i => √(g i) ^ 2) = g := funext fun i => sq_sqrt (hg i)
  unfold entropy at h
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => (X x).variance_le_loss hp hg) hC)

/-- The same statement expressed as the mean of the one-site conditional
entropies. -/
theorem tensorisation_conditional (hp : ∀ i, 0 < p i) (hC : 0 ≤ C)
    (hls : ∀ f, entropy p f ≤ C * localVariance p X f) (hg : ∀ i, 0 ≤ g i) :
    ent p g ≤ C * ∑ x, tot p ((X x).conditionalEnt p g) := by
  simpa only [Update.loss_eq_conditional _ hp] using tensorisation hp hC hls hg

/-- One step of the heat bath updates a uniformly chosen site. By
reversibility the same formula acts on density ratios and observables.
The definition agrees with Walk.step in the pointwise mixing proof. -/
def heatBath (p : Ω → ℝ) (X : V → Update Ω T) (g : Ω → ℝ) (i : Ω) :=
  (∑ x, (X x).avg p g i) / (Fintype.card V : ℝ)

lemma heatBath_nn (hp : ∀ i, 0 < p i) (hg : ∀ i, 0 ≤ g i) (i : Ω) :
    0 ≤ heatBath p X g i :=
  div_nonneg (Finset.sum_nonneg fun x _ => (X x).avg_nn hp hg i) (by positivity)

omit [Fintype V] in
private lemma tot_scale (p g : Ω → ℝ) (a : ℝ) :
    tot p (fun i => a * g i) = a * tot p g := by
  unfold tot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype V] in
private lemma ent_scale (p g : Ω → ℝ) (a : ℝ) :
    ent p (fun i => a * g i) = a * ent p g := by
  unfold ent
  rw [tot_scale, scale_plog, mul_sub]
  suffices (∑ i, p i * plog (a * g i)) =
      tot p g * plog a + a * ∑ i, p i * plog (g i) by
    linarith only [this]
  unfold tot
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [scale_plog]
  ring

omit [Fintype V] in
private lemma ent_sum_le (hp : ∀ i, 0 < p i) (s : Finset V) (Z : V → Ω → ℝ)
    (hz : ∀ x i, 0 ≤ Z x i) :
    ent p (fun i => ∑ x ∈ s, Z x i) ≤ ∑ x ∈ s, ent p (Z x) := by
  induction s using Finset.induction_on with
  | empty => simp [ent, tot, plog]
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have h := ent_subadd hp (hz x) (Y := fun i => ∑ y ∈ s, Z y i)
      (fun i => Finset.sum_nonneg fun y _ => hz y i)
    exact h.trans (add_le_add le_rfl ih)

lemma entropy_convex (hp : ∀ i, 0 < p i) (hg : ∀ i, 0 ≤ g i) :
    ent p (heatBath p X g) ≤
    (Fintype.card V : ℝ)⁻¹ * ∑ x, ent p ((X x).avg p g) := by
  unfold heatBath
  simp only [div_eq_inv_mul]
  rw [ent_scale]
  exact mul_le_mul_of_nonneg_left (ent_sum_le hp Finset.univ
    (fun x => (X x).avg p g) (fun x => (X x).avg_nn hp hg)) (by positivity)

variable [Nonempty V]

private lemma card_pos (V : Type*) [Fintype V] [Nonempty V] :
    0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos

lemma tot_heatBath (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (g : Ω → ℝ) :
    tot p (heatBath p X g) = tot p g := by
  unfold heatBath
  simp only [div_eq_inv_mul]
  rw [tot_scale]
  have he : tot p (fun i => ∑ x, (X x).avg p g i) = ∑ _x : V, tot p g := by
    conv_rhs => arg 2; ext x; rw [← (X x).tot_avg hp]
    simp only [tot, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (card_pos V).ne']

theorem entropy_contraction (hp : ∀ i, 0 < p i) (hC : 0 < C)
    (hls : ∀ f, entropy p f ≤ C * localVariance p X f) (hg : ∀ i, 0 ≤ g i) :
    ent p (heatBath p X g) ≤ (1 - (C * Fintype.card V)⁻¹) * ent p g := by
  apply (entropy_convex hp hg).trans
  have h := tensorisation hp hC.le hls hg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hn := card_pos V
  apply le_of_mul_le_mul_left _ (mul_pos hC hn)
  rw [← mul_assoc, ← mul_assoc _ (1-_) _, mul_sub, mul_one,
    mul_inv_cancel₀ (mul_pos hC hn).ne', mul_assoc C _ (↑(Fintype.card V) : ℝ)⁻¹,
    mul_inv_cancel₀ hn.ne', mul_one]
  linarith only [h]

omit [Fintype V] [Nonempty V] in
lemma entropy_nonnegative (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hg : ∀ i, 0 ≤ g i) : 0 ≤ ent p g := by
  have h1 : tot p (fun _ => 1) ≤ 1 := by simpa only [tot, mul_one] using hs.le
  simpa only [Real.log_one, mul_zero, Finset.sum_const_zero] using
    ent_dual hp hg (fun _ => zero_le_one) (fun _ _ => zero_lt_one) h1

/-- Iteration without a separate lower bound on C times the number of sites. -/
theorem entropy_decay (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hC : 0 < C)
    (hls : ∀ f, entropy p f ≤ C * localVariance p X f) (hg : ∀ i, 0 ≤ g i)
    (t : ℕ) : ent p ((heatBath p X)^[t] g) ≤
      exp (-(t : ℝ)/(C * Fintype.card V)) * ent p g := by
  let D := C * Fintype.card V
  have hd : 1 - D⁻¹ ≤ exp (-D⁻¹) := by
    linarith only [Real.add_one_le_exp (-D⁻¹)]
  induction t generalizing g with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, Nat.cast_succ,
      show -((t:ℝ)+1)/(C*Fintype.card V) = -(t:ℝ)/(C*Fintype.card V) + -D⁻¹ by
        unfold D
        ring, exp_add, mul_assoc]
    exact (ih (heatBath_nn hp hg)).trans
      (mul_le_mul_of_nonneg_left ((entropy_contraction hp hC hls hg).trans
        (mul_le_mul_of_nonneg_right hd (entropy_nonnegative hp hs hg))) (exp_pos _).le)

/-! ## The heat bath on probability distributions

The row at i is the mean of the one-site conditional laws. A step
on a density corresponds to multiplying the law from the right by
this stochastic matrix. -/

def redrawKernel (p : Ω → ℝ) (X : V → Update Ω T) (i j : Ω) :=
  (∑ x, (X x).w p i j) / (Fintype.card V : ℝ)

omit [Nonempty V] in
lemma kernel_nonneg (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (i j : Ω) :
    0 ≤ redrawKernel p X i j :=
  div_nonneg (Finset.sum_nonneg fun x _ => (X x).w_nn hp i j) (by positivity)

omit [Nonempty V] in
lemma kernel_reversible (p : Ω → ℝ) (X : V → Update Ω T) (i j : Ω) :
    p i * redrawKernel p X i j = p j * redrawKernel p X j i := by
  unfold redrawKernel
  rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
  exact congrArg (· / (Fintype.card V : ℝ))
    (Finset.sum_congr rfl fun x _ => (X x).reversible p i j)

omit [Nonempty V] in
lemma kernel_action (p : Ω → ℝ) (X : V → Update Ω T) (g : Ω → ℝ) (i : Ω) :
    (∑ j, redrawKernel p X i j * g j) = heatBath p X g i := by
  simp only [redrawKernel, div_eq_inv_mul, mul_assoc, Finset.sum_mul,
    ← Finset.mul_sum, heatBath, Update.avg]
  rw [Finset.sum_comm]

lemma kernel_row (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (i : Ω) :
    (∑ j, redrawKernel p X i j) = 1 := by
  unfold redrawKernel
  simp only [div_eq_inv_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Update.row_sum _ p hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ (card_pos V).ne']

omit [Nonempty V] in
theorem update_density (p : Ω → ℝ) (X : V → Update Ω T) (g : Ω → ℝ) (j : Ω) :
    (∑ i, p i * g i * redrawKernel p X i j) = p j * heatBath p X g j := by
  rw [← kernel_action, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm, kernel_reversible, mul_assoc]

/-- The t-step transition probabilities are nonnegative and sum to one. -/
theorem stochastic (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (t : ℕ) (i : Ω) :
    (∀ j, 0 ≤ (heatBath p X)^[t] (fun k => if j = k then 1 else 0) i) ∧
    (∑ j, (heatBath p X)^[t] (fun k => if j = k then 1 else 0) i) = 1 := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact ⟨fun _ => by split <;> norm_num, by simp⟩
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨fun j => heatBath_nn hp (fun k => (ih k).1 j) i, ?_⟩
    simp_rw [← kernel_action]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, fun k => (ih k).2, mul_one] using kernel_row hp X i

#print axioms Update.loss_eq_relative
#print axioms tensorisation
#print axioms tensorisation_conditional
#print axioms entropy_contraction
#print axioms entropy_decay
#print axioms update_density
#print axioms stochastic
end Chain
end Flags.Secant
