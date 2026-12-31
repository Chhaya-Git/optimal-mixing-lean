module
public import Clipped44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Bounded44: the bounded differences tail in the proof of `eq:cap` (`Sweep.tex`)

`Clipped44.cap_window_prob` reduces `eq:cap` to the lower tail of the truncated sum
`F = ∑_{i ∈ S} min(X_i, a)` under the finite product weights `prodP μ`.  This file bounds that
tail by an elementary finite McDiarmid inequality.

Generic bounded differences (`Osc F b`: changing one coordinate moves `F` by at most `b`):
* `scalar_mgf`     : one coordinate, finite Jensen with an independent copy, then
                     `cosh x ≤ exp(x²/2)`: `E exp(l (E g - g)) ≤ exp(l² b²/2)`.
* `mean_avg1`      : averaging one coordinate preserves the mean (the involution
                     `(ω, x) ↦ (ω[k := x], ω k)` of the doubled product).
* `avgS`, `avgS_insert` : average over a finite set of coordinates, built one coordinate at a time.
* `mgf_avgS`       : martingale induction, `E_A exp(-l F) ≤ exp(-l E_A F + |A| l² b²/2)`.
* `tail_lam`, `bounded_differences` : `P(F < E F - e) ≤ exp(-e²/(2 N b²))` for `|J| ≤ N`.

The truncated sum (`h_j(x) ∈ [0,1]`, `∑_{i ∈ S} h_j(x)_i ≤ 1`):
* `min_mul_bounds` : `(1-u) min(z,a) ≤ min(z(1-u),a) ≤ min(z,a)`.
* `osc_trunc`      : `Osc F (2a)`, better than the `4a` in the paper.

Integrated:
* `cap_window_tail` : with the hypotheses of `Clipped44.cap_window_prob`, unit mass per child,
  `0 < a`, `0 ≤ e` and `|J| ≤ N`, the probability that some deletion of at most `k` labels
  violates `Cap` is at most `exp(-e²/(8 N a²))`.
* `paper_rate`     : with `a = c/d` and `N = d`, the exponent is `e² d/(8 c²)`.
-/

noncomputable section
open scoped Classical
open Finset Real Function

namespace Bounded44
open Clipped44

/-! ### One coordinate -/

section Scalar
variable {Y : Type*} [Fintype Y]

/-- **One-coordinate exponential moment.**  For weights `ν` and `|g x - g y| ≤ b`,
`∑_x ν x exp(l (m - g x)) ≤ exp(l² b²/2)` where `m = ∑_y ν y g y`. -/
theorem scalar_mgf {ν : Y → ℝ} (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) {g : Y → ℝ} {b : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ b) (l : ℝ) :
    ∑ x, ν x * exp (l * (∑ y, ν y * g y - g x)) ≤ exp (l ^ 2 * b ^ 2 / 2) := by
  set E := exp (l ^ 2 * b ^ 2 / 2) with hE
  have hJ : ∀ x, exp (l * (∑ y, ν y * g y - g x)) ≤ ∑ y, ν y * exp (l * (g y - g x)) := by
    intro x
    have e : l * (∑ y, ν y * g y - g x) = ∑ y, ν y • (l * (g y - g x)) := by
      simp only [smul_eq_mul]
      calc l * (∑ y, ν y * g y - g x) = l * ∑ y, ν y * g y - l * g x * ∑ y, ν y := by
            rw [hν1]; ring
        _ = ∑ y, ν y * (l * (g y - g x)) := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun y _ => by ring
    rw [e]
    have := convexOn_exp.map_sum_le (t := univ) (w := ν) (p := fun y => l * (g y - g x))
      (fun y _ => hν0 y) hν1 (fun _ _ => Set.mem_univ _)
    simpa only [smul_eq_mul] using this
  have hswap : ∑ x, ∑ y, ν x * ν y * exp (l * (g y - g x)) =
      ∑ x, ∑ y, ν x * ν y * exp (-(l * (g y - g x))) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have : -(l * (g y - g x)) = l * (g x - g y) := by ring
    rw [this]
    ring
  have key : ∀ x y, ν x * ν y * exp (l * (g y - g x)) + ν x * ν y * exp (-(l * (g y - g x))) ≤
      2 * (ν x * ν y * E) := by
    intro x y
    have hd : (g y - g x) ^ 2 ≤ b ^ 2 := by
      have := abs_le.mp (hg y x)
      nlinarith
    have hd2 : (l * (g y - g x)) ^ 2 / 2 ≤ l ^ 2 * b ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_left hd (sq_nonneg l)
      rw [mul_pow]
      linarith
    have hc : exp (l * (g y - g x)) + exp (-(l * (g y - g x))) ≤ 2 * E := by
      have h1 := cosh_le_exp_half_sq (l * (g y - g x))
      rw [cosh_eq] at h1
      have h2 := exp_le_exp.mpr hd2
      linarith
    calc _ = ν x * ν y * (exp (l * (g y - g x)) + exp (-(l * (g y - g x)))) := by ring
      _ ≤ ν x * ν y * (2 * E) := mul_le_mul_of_nonneg_left hc (mul_nonneg (hν0 x) (hν0 y))
      _ = 2 * (ν x * ν y * E) := by ring
  have hsum : ∑ x, ∑ y, ν x * ν y * exp (l * (g y - g x)) ≤ E := by
    have h2 := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => key x y
    simp_rw [sum_add_distrib] at h2
    rw [← hswap] at h2
    have hc : ∑ x, ∑ y, 2 * (ν x * ν y * E) = 2 * E := by
      calc ∑ x, ∑ y, 2 * (ν x * ν y * E) = ∑ x, 2 * E * ν x * ∑ y, ν y :=
            sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
        _ = 2 * E := by rw [hν1]; simp_rw [mul_one]; rw [← mul_sum, hν1, mul_one]
    linarith
  calc ∑ x, ν x * exp (l * (∑ y, ν y * g y - g x))
      ≤ ∑ x, ν x * ∑ y, ν y * exp (l * (g y - g x)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hJ x) (hν0 x)
    _ = ∑ x, ∑ y, ν x * ν y * exp (l * (g y - g x)) :=
        sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ ≤ E := hsum

/-- The same bound written for `exp(-l g)`. -/
theorem scalar_mgf' {ν : Y → ℝ} (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1) {g : Y → ℝ} {b : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ b) (l : ℝ) :
    ∑ x, ν x * exp (-(l * g x)) ≤ exp (-(l * ∑ y, ν y * g y) + l ^ 2 * b ^ 2 / 2) := by
  have h := scalar_mgf hν0 hν1 hg l
  have e : ∀ x, ν x * exp (-(l * g x)) =
      exp (-(l * ∑ y, ν y * g y)) * (ν x * exp (l * (∑ y, ν y * g y - g x))) := by
    intro x
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  rw [sum_congr rfl fun x _ => e x, ← mul_sum, exp_add]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

end Scalar

/-! ### Averaging coordinates of the product -/

section Average
variable {J : Type*} [Fintype J] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)]

/-- Average over coordinate `k`, the other coordinates fixed. -/
def avg1 (μ : ∀ j, Ωc j → ℝ) (k : J) (H : (∀ j, Ωc j) → ℝ) (ω : ∀ j, Ωc j) : ℝ :=
  ∑ x, μ k x * H (update ω k x)

/-- Average over the coordinates in `A`, the others fixed at `ω`. -/
def avgS (μ : ∀ j, Ωc j → ℝ) (A : Finset J) (H : (∀ j, Ωc j) → ℝ) (ω : ∀ j, Ωc j) : ℝ :=
  ∑ y, prodP μ y * H (A.piecewise y ω)

/-- Bounded differences: changing coordinate `k` moves `F` by at most `b`. -/
def Osc (F : (∀ j, Ωc j) → ℝ) (b : ℝ) : Prop :=
  ∀ ω k (x : Ωc k), |F (update ω k x) - F ω| ≤ b

variable (μ : ∀ j, Ωc j → ℝ)

lemma prodP_update (ω : ∀ j, Ωc j) (k : J) (x : Ωc k) :
    prodP μ (update ω k x) = μ k x * ∏ j ∈ univ.erase k, μ j (ω j) := by
  unfold prodP
  rw [← mul_prod_erase univ (fun j => μ j (update ω k x j)) (mem_univ k)]
  simp only [update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]

lemma prodP_split (ω : ∀ j, Ωc j) (k : J) :
    prodP μ ω = μ k (ω k) * ∏ j ∈ univ.erase k, μ j (ω j) := by
  have h := prodP_update μ ω k (ω k)
  rwa [update_eq_self] at h

/-- **Averaging one coordinate preserves the mean** (sum invariance of `prodP` under replacing
one coordinate). -/
theorem mean_avg1 (hμ1 : ∀ j, ∑ x, μ j x = 1) (k : J) (H : (∀ j, Ωc j) → ℝ) :
    mean (prodP μ) (avg1 μ k H) = mean (prodP μ) H := by
  let Φ : (∀ j, Ωc j) × Ωc k → ℝ :=
    fun p => μ k (p.1 k) * (prodP μ (update p.1 k p.2) * H (update p.1 k p.2))
  let e : (∀ j, Ωc j) × Ωc k → (∀ j, Ωc j) × Ωc k := fun p => (update p.1 k p.2, p.1 k)
  have he : Involutive e := by
    rintro ⟨ω, x⟩
    simp only [e, update_self, update_idem, update_eq_self]
  have h1 : mean (prodP μ) (avg1 μ k H) = ∑ p, Φ p := by
    rw [Fintype.sum_prod_type]
    unfold mean avg1
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Φ]
    rw [prodP_update, prodP_split μ ω k]
    ring
  have h2 : ∑ p, Φ p = ∑ p, Φ (e p) := by
    have := Equiv.sum_comp (Involutive.toPerm e he) Φ
    rw [Involutive.coe_toPerm] at this
    exact this.symm
  have h3 : ∑ p, Φ (e p) = mean (prodP μ) H := by
    rw [Fintype.sum_prod_type]
    unfold mean
    refine sum_congr rfl fun ω _ => ?_
    simp only [Φ, e, update_self, update_idem, update_eq_self]
    rw [← sum_mul, hμ1, one_mul]
  rw [h1, h2, h3]

lemma update_piecewise (A : Finset J) {k : J} (hk : k ∉ A) (y ω : ∀ j, Ωc j) (z : Ωc k) :
    update (A.piecewise y ω) k z = A.piecewise y (update ω k z) := by
  funext j
  by_cases hj : j = k
  · subst hj
    rw [update_self, piecewise_eq_of_notMem _ _ _ hk, update_self]
  · rw [update_of_ne hj]
    by_cases hA : j ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hA, piecewise_eq_of_mem _ _ _ hA]
    · rw [piecewise_eq_of_notMem _ _ _ hA, piecewise_eq_of_notMem _ _ _ hA, update_of_ne hj]

lemma piecewise_update_left (A : Finset J) {k : J} (hk : k ∉ A) (y w : ∀ j, Ωc j) (z : Ωc k) :
    A.piecewise (update y k z) w = A.piecewise y w := by
  funext j
  by_cases hA : j ∈ A
  · have hj : j ≠ k := fun h => hk (h ▸ hA)
    rw [piecewise_eq_of_mem _ _ _ hA, piecewise_eq_of_mem _ _ _ hA, update_of_ne hj]
  · rw [piecewise_eq_of_notMem _ _ _ hA, piecewise_eq_of_notMem _ _ _ hA]

lemma avgS_empty (hμ1 : ∀ j, ∑ x, μ j x = 1) (H : (∀ j, Ωc j) → ℝ) (ω : ∀ j, Ωc j) :
    avgS μ ∅ H ω = H ω := by
  unfold avgS
  simp only [piecewise_empty]
  rw [← sum_mul, sum_prodP μ hμ1, one_mul]

lemma avgS_univ (H : (∀ j, Ωc j) → ℝ) (ω : ∀ j, Ωc j) :
    avgS μ univ H ω = mean (prodP μ) H := by
  unfold avgS mean
  simp only [piecewise_univ]

/-- **Tower step.**  Averaging over `insert k A` is averaging over `A`, then over `k`. -/
theorem avgS_insert (hμ1 : ∀ j, ∑ x, μ j x = 1) {A : Finset J} {k : J} (hk : k ∉ A)
    (H : (∀ j, Ωc j) → ℝ) (ω : ∀ j, Ωc j) :
    avgS μ (insert k A) H ω = avg1 μ k (avgS μ A H) ω := by
  have h1 : avgS μ (insert k A) H ω =
      mean (prodP μ) (fun y => H (A.piecewise y (update ω k (y k)))) := by
    unfold avgS mean
    refine sum_congr rfl fun y _ => ?_
    rw [piecewise_insert, update_piecewise A hk]
  rw [h1, ← mean_avg1 μ hμ1 k]
  unfold mean avg1 avgS
  simp only [update_self, piecewise_update_left A hk]
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- Averaging over `A ∌ k` keeps the bounded difference in coordinate `k`. -/
lemma osc_avgS (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) {F : (∀ j, Ωc j) → ℝ}
    {b : ℝ} (hF : Osc F b) (A : Finset J) {k : J} (hk : k ∉ A) (ω : ∀ j, Ωc j) (x : Ωc k) :
    |avgS μ A F (update ω k x) - avgS μ A F ω| ≤ b := by
  unfold avgS
  rw [← sum_sub_distrib]
  calc |∑ y, (prodP μ y * F (A.piecewise y (update ω k x)) - prodP μ y * F (A.piecewise y ω))|
      ≤ ∑ y, |prodP μ y * F (A.piecewise y (update ω k x)) - prodP μ y * F (A.piecewise y ω)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, prodP μ y * b := by
        refine sum_le_sum fun y _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (prodP_nonneg μ hμ0 y),
          ← update_piecewise A hk]
        exact mul_le_mul_of_nonneg_left (hF _ k x) (prodP_nonneg μ hμ0 y)
    _ = b := by rw [← sum_mul, sum_prodP μ hμ1, one_mul]

/-! ### Martingale induction and the tail -/

/-- **Exponential moment by induction over the averaged coordinates.** -/
theorem mgf_avgS (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) {F : (∀ j, Ωc j) → ℝ}
    {b : ℝ} (hF : Osc F b) (l : ℝ) (A : Finset J) :
    ∀ ω, avgS μ A (fun z => exp (-(l * F z))) ω ≤
      exp (-(l * avgS μ A F ω) + A.card * (l ^ 2 * b ^ 2 / 2)) := by
  induction A using Finset.induction_on with
  | empty =>
    intro ω
    rw [avgS_empty μ hμ1, avgS_empty μ hμ1, card_empty, Nat.cast_zero, zero_mul, add_zero]
  | insert k A hk ih =>
    intro ω
    rw [avgS_insert μ hμ1 hk, avgS_insert μ hμ1 hk, card_insert_of_notMem hk]
    set c := (A.card : ℝ) * (l ^ 2 * b ^ 2 / 2)
    set g : Ωc k → ℝ := fun x => avgS μ A F (update ω k x)
    have hg : ∀ x y, |g x - g y| ≤ b := by
      intro x y
      have := osc_avgS μ hμ0 hμ1 hF A hk (update ω k y) x
      rwa [update_idem] at this
    have h1 : avg1 μ k (avgS μ A fun z => exp (-(l * F z))) ω ≤
        exp c * ∑ x, μ k x * exp (-(l * g x)) := by
      unfold avg1
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      calc μ k x * avgS μ A (fun z => exp (-(l * F z))) (update ω k x)
          ≤ μ k x * exp (-(l * g x) + c) := mul_le_mul_of_nonneg_left (ih _) (hμ0 k x)
        _ = exp c * (μ k x * exp (-(l * g x))) := by rw [exp_add]; ring
    have h2 := scalar_mgf' (hμ0 k) (hμ1 k) hg l
    have hm : ∑ y, μ k y * g y = avg1 μ k (avgS μ A F) ω := rfl
    rw [hm] at h2
    calc _ ≤ exp c * ∑ x, μ k x * exp (-(l * g x)) := h1
      _ ≤ exp c * exp (-(l * avg1 μ k (avgS μ A F) ω) + l ^ 2 * b ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = _ := by
          rw [← exp_add]
          congr 1
          push_cast
          ring

lemma exists_point (hμ1 : ∀ j, ∑ x, μ j x = 1) : Nonempty (∀ j, Ωc j) := by
  have : ∀ j, Nonempty (Ωc j) := by
    intro j
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h := hμ1 j
    rw [univ_eq_empty, sum_empty] at h
    exact zero_ne_one h
  exact ⟨fun j => Classical.choice (this j)⟩

/-- **Chernoff form.**  For every `l ≥ 0`,
`P(F < E F - e) ≤ exp(-l e + |J| l² b²/2)`. -/
theorem tail_lam (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) {F : (∀ j, Ωc j) → ℝ}
    {b : ℝ} (hF : Osc F b) {l : ℝ} (hl : 0 ≤ l) (e : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => F ω < mean (prodP μ) F - e), prodP μ ω ≤
      exp (-(l * e) + Fintype.card J * (l ^ 2 * b ^ 2 / 2)) := by
  obtain ⟨ω0⟩ := exists_point μ hμ1
  set M := mean (prodP μ) F
  have hP := prodP_nonneg μ hμ0
  have hmgf := mgf_avgS μ hμ0 hμ1 hF l univ ω0
  rw [avgS_univ, avgS_univ, card_univ] at hmgf
  calc ∑ ω ∈ univ.filter (fun ω => F ω < M - e), prodP μ ω
      ≤ ∑ ω ∈ univ.filter (fun ω => F ω < M - e), prodP μ ω * exp (l * (M - e - F ω)) := by
        refine sum_le_sum fun ω hω => ?_
        have hlt := (mem_filter.mp hω).2
        have h1 : 1 ≤ exp (l * (M - e - F ω)) :=
          one_le_exp (mul_nonneg hl (by linarith))
        nlinarith [hP ω]
    _ ≤ ∑ ω, prodP μ ω * exp (l * (M - e - F ω)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun ω _ _ => mul_nonneg (hP ω) (exp_pos _).le
    _ = exp (l * (M - e)) * mean (prodP μ) (fun z => exp (-(l * F z))) := by
        unfold mean
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [mul_left_comm, ← exp_add]
        congr 2
        ring
    _ ≤ exp (l * (M - e)) * exp (-(l * M) + Fintype.card J * (l ^ 2 * b ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hmgf (exp_pos _).le
    _ = _ := by
        rw [← exp_add]
        congr 1
        ring

/-- **Bounded differences on the finite independent product.**  If changing one coordinate moves
`F` by at most `b > 0`, `e ≥ 0` and `|J| ≤ N` with `N > 0`, then
`P(F < E F - e) ≤ exp(-e²/(2 N b²))`. -/
theorem bounded_differences (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1)
    {F : (∀ j, Ωc j) → ℝ} {b : ℝ} (hF : Osc F b) (hb : 0 < b) {e : ℝ} (he : 0 ≤ e) {N : ℝ}
    (hN : (Fintype.card J : ℝ) ≤ N) (hN0 : 0 < N) :
    ∑ ω ∈ univ.filter (fun ω => F ω < mean (prodP μ) F - e), prodP μ ω ≤
      exp (-(e ^ 2 / (2 * N * b ^ 2))) := by
  set l := e / (N * b ^ 2)
  have hl : 0 ≤ l := div_nonneg he (by positivity)
  refine (tail_lam μ hμ0 hμ1 hF hl e).trans (exp_le_exp.mpr ?_)
  have h1 : (Fintype.card J : ℝ) * (l ^ 2 * b ^ 2 / 2) ≤ N * (l ^ 2 * b ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : -(l * e) + N * (l ^ 2 * b ^ 2 / 2) = -(e ^ 2 / (2 * N * b ^ 2)) := by
    simp only [l]
    field_simp
    ring
  linarith

/-- The same with `N = |J|`. -/
theorem bounded_differences_card [Nonempty J] (hμ0 : ∀ j x, 0 ≤ μ j x)
    (hμ1 : ∀ j, ∑ x, μ j x = 1) {F : (∀ j, Ωc j) → ℝ} {b : ℝ} (hF : Osc F b) (hb : 0 < b) {e : ℝ}
    (he : 0 ≤ e) :
    ∑ ω ∈ univ.filter (fun ω => F ω < mean (prodP μ) F - e), prodP μ ω ≤
      exp (-(e ^ 2 / (2 * Fintype.card J * b ^ 2))) :=
  bounded_differences μ hμ0 hμ1 hF hb he le_rfl (by exact_mod_cast Fintype.card_pos)

end Average

/-! ### The truncated sum has bounded differences `2a` -/

section Trunc

/-- `(1-u) min(z,a) ≤ min(z(1-u),a) ≤ min(z,a)` for `z ≥ 0`, `0 ≤ u ≤ 1`, `a ≥ 0`. -/
lemma min_mul_bounds {z u a : ℝ} (hz : 0 ≤ z) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ha : 0 ≤ a) :
    (1 - u) * min z a ≤ min (z * (1 - u)) a ∧ min (z * (1 - u)) a ≤ min z a := by
  have hm0 : 0 ≤ min z a := le_min hz ha
  refine ⟨le_min ?_ ?_, min_le_min ?_ le_rfl⟩
  · calc (1 - u) * min z a ≤ (1 - u) * z := mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      _ = z * (1 - u) := mul_comm _ _
  · have : (1 - u) * min z a ≤ min z a := by nlinarith
    exact this.trans (min_le_right _ _)
  · nlinarith

/-- One label: `|min(z(1-u),a) - min(z(1-v),a)| ≤ (u+v) a`. -/
lemma min_diff_le {z u v a : ℝ} (hz : 0 ≤ z) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1) (ha : 0 ≤ a) :
    |min (z * (1 - u)) a - min (z * (1 - v)) a| ≤ (u + v) * a := by
  obtain ⟨hu, hu'⟩ := min_mul_bounds hz hu0 hu1 ha
  obtain ⟨hv, hv'⟩ := min_mul_bounds hz hv0 hv1 ha
  have hm0 : 0 ≤ min z a := le_min hz ha
  have hma : min z a ≤ a := min_le_right _ _
  have h1 : u * min z a ≤ u * a := mul_le_mul_of_nonneg_left hma hu0
  have h2 : v * min z a ≤ v * a := mul_le_mul_of_nonneg_left hma hv0
  have h3 : 0 ≤ u * a := mul_nonneg hu0 ha
  have h4 : 0 ≤ v * a := mul_nonneg hv0 ha
  rw [abs_le]
  constructor <;> nlinarith

variable {J ι : Type*} [Fintype J] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)]

lemma Xp_update (h : ∀ j, Ωc j → ι → ℝ) (ω : ∀ j, Ωc j) (k : J) (x : Ωc k) (i : ι) :
    Xp h (update ω k x) i = (∏ j ∈ univ.erase k, (1 - h j (ω j) i)) * (1 - h k x i) := by
  unfold Xp
  rw [← mul_prod_erase univ (fun j => 1 - h j (update ω k x j) i) (mem_univ k), mul_comm]
  simp only [update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]

/-- **Bounded differences of the truncated sum.**  If each child's vector has entries in `[0,1]`
and mass at most one on `S`, changing one child moves `∑_{i ∈ S} min(X_i, a)` by at most `2a`. -/
theorem osc_trunc {h : ∀ j, Ωc j → ι → ℝ} (S : Finset ι) {a : ℝ} (ha : 0 ≤ a)
    (hh0 : ∀ j x i, 0 ≤ h j x i) (hh1 : ∀ j x i, h j x i ≤ 1)
    (hmass : ∀ j x, ∑ i ∈ S, h j x i ≤ 1) :
    Osc (fun ω => ∑ i ∈ S, min (Xp h ω i) a) (2 * a) := by
  intro ω k x
  simp only
  rw [← sum_sub_distrib]
  have hc : ∀ i, 0 ≤ ∏ j ∈ univ.erase k, (1 - h j (ω j) i) :=
    fun i => prod_nonneg fun j _ => by linarith [hh1 j (ω j) i]
  have hω : ∀ i, Xp h ω i = (∏ j ∈ univ.erase k, (1 - h j (ω j) i)) * (1 - h k (ω k) i) := by
    intro i
    have := Xp_update h ω k (ω k) i
    rwa [update_eq_self] at this
  calc |∑ i ∈ S, (min (Xp h (update ω k x) i) a - min (Xp h ω i) a)|
      ≤ ∑ i ∈ S, |min (Xp h (update ω k x) i) a - min (Xp h ω i) a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (h k x i + h k (ω k) i) * a := by
        refine sum_le_sum fun i _ => ?_
        rw [Xp_update, hω]
        exact min_diff_le (hc i) (hh0 k x i) (hh1 k x i) (hh0 k (ω k) i) (hh1 k (ω k) i) ha
    _ = (∑ i ∈ S, h k x i + ∑ i ∈ S, h k (ω k) i) * a := by rw [← sum_add_distrib, sum_mul]
    _ ≤ 2 * a := by
        have := hmass k x
        have := hmass k (ω k)
        nlinarith

end Trunc

/-! ### The simultaneous cap tail -/

section Window
variable {J ι : Type*} [Fintype J] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)]
  {μ : ∀ j, Ωc j → ℝ} {h : ∀ j, Ωc j → ι → ℝ}

/-- **Lower tail of the truncated sum.**  `P(∑_S min(X_i,a) < E - e) ≤ exp(-e²/(8 N a²))`. -/
theorem trunc_tail (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1)
    (hh0 : ∀ j x i, 0 ≤ h j x i) (hh1 : ∀ j x i, h j x i ≤ 1)
    (S : Finset ι) (hmass : ∀ j x, ∑ i ∈ S, h j x i ≤ 1) {a e N : ℝ} (ha : 0 < a) (he : 0 ≤ e)
    (hN : (Fintype.card J : ℝ) ≤ N) (hN0 : 0 < N) :
    ∑ ω ∈ univ.filter (fun ω => ∑ i ∈ S, min (Xp h ω i) a <
        mean (prodP μ) (fun ω => ∑ i ∈ S, min (Xp h ω i) a) - e), prodP μ ω ≤
      exp (-(e ^ 2 / (8 * N * a ^ 2))) := by
  have := bounded_differences μ hμ0 hμ1 (osc_trunc S ha.le hh0 hh1 hmass) (by linarith) he hN hN0
  have e8 : 2 * N * (2 * a) ^ 2 = 8 * N * a ^ 2 := by ring
  rwa [e8] at this

/-- **`eq:cap` in the window with its tail.**  Hypotheses of `Clipped44.cap_window_prob`, plus
unit mass of each child's vector on `S`, `0 < a`, `0 ≤ e` and `|J| ≤ N`, `0 < N`.  The probability
that some deletion of at most `k` labels violates
`Cap (X) T a (q e^{-R} (1 - exp(2ρ(1+R))/B) - e - k a)` is at most `exp(-e²/(8 N a²))`. -/
theorem cap_window_tail (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4) (hh0 : ∀ j x i, 0 ≤ h j x i) (hhρ : ∀ j x i, h j x i ≤ ρ)
    (S : Finset ι) (hmass : ∀ j x, ∑ i ∈ S, h j x i ≤ 1) {d s₂ R B a e N : ℝ} (k : ℕ)
    (hd : ∑ i ∈ S, ∑ j, pm μ h j i ≤ d) (hs₂ : ∑ i ∈ S, ∑ j, pm μ h j i ^ 2 ≤ s₂)
    (hR : d + s₂ / (2 * (1 - ρ)) ≤ S.card * R) (hR0 : 0 ≤ 1 + R)
    (hB : exp (2 * ρ * (1 + R)) ≤ B) (ha : B * (exp (-R) * (1 + R)) ≤ a) (ha0 : 0 < a)
    (he : 0 ≤ e) (hN : (Fintype.card J : ℝ) ≤ N) (hN0 : 0 < N) :
    ∑ ω ∈ univ.filter (fun ω => ∃ T ⊆ S, (S \ T).card ≤ k ∧
        ¬ Cap (Xp h ω) T a (S.card * exp (-R) * (1 - exp (2 * ρ * (1 + R)) / B) - e - k * a)),
        prodP μ ω ≤
      exp (-(e ^ 2 / (8 * N * a ^ 2))) :=
  (cap_window_prob hμ0 hμ1 hρ0 hρ hh0 hhρ S k hd hs₂ hR hR0 hB ha).trans
    (trunc_tail hμ0 hμ1 hh0 (fun j x i => (hhρ j x i).trans (by linarith)) S hmass ha0 he hN hN0)

/-- **Paper scale.**  With `a = c/d` and `N = d` the exponent is `e² d/(8 c²)`; for
`c = ℓ^{7/2}`, `e = 1` this is the `d/(8 ℓ⁷)` behind `exp(-Ω(d/ℓ⁷))` in `Sweep.tex`. -/
lemma paper_rate {e c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    e ^ 2 / (8 * d * (c / d) ^ 2) = e ^ 2 * d / (8 * c ^ 2) := by
  field_simp

end Window

end Bounded44

#print axioms Bounded44.scalar_mgf
#print axioms Bounded44.scalar_mgf'
#print axioms Bounded44.mean_avg1
#print axioms Bounded44.avgS_insert
#print axioms Bounded44.osc_avgS
#print axioms Bounded44.mgf_avgS
#print axioms Bounded44.tail_lam
#print axioms Bounded44.bounded_differences
#print axioms Bounded44.bounded_differences_card
#print axioms Bounded44.min_mul_bounds
#print axioms Bounded44.min_diff_le
#print axioms Bounded44.osc_trunc
#print axioms Bounded44.trunc_tail
#print axioms Bounded44.cap_window_tail
#print axioms Bounded44.paper_rate
