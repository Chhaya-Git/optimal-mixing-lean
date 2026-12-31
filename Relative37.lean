module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A relative conditional resampling estimate for scalar tests

For the scalar tests of Paper B, with C the bound on absolute residuals
relative to H, the conclusion of resample is

  E[G² T²/H] ≤ C (8 · average conditional variance of G + e · E[G²]).

The proof uses Young's inequality on pairs of observations before summing.
The auxiliary quotient T/H is zero on a zero denominator. We bound its
oscillation at an endpoint where H vanishes by two, so no positive lower
bound on H is needed. The final theorem derives C = 3 for tests in [0,1].

The graph-specific estimates of the oscillation e and the incidence of
the conditional experiments are outside this file.
-/

noncomputable section
open Finset
namespace PaperB.Relative

private def osc (e h : ℝ) := if h = 0 then 2 else e / h

private lemma restore {h t : ℝ} (ht : |t| ≤ h) : h * (t / h) = t := by
  by_cases z : h = 0
  · rw [z] at ht
    simp [abs_nonpos_iff.mp ht]
  · exact mul_div_cancel₀ _ z

private lemma ratio {h t : ℝ} (ht : |t| ≤ h) : |t / h| ≤ 1 := by
  by_cases z : h = 0
  · simp [z]
  · have hp := lt_of_le_of_ne ((abs_nonneg _).trans ht) (Ne.symm z)
    rw [abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (by simpa using ht)

private lemma oscillation {h k t s e : ℝ} (ht : |t| ≤ h) (hs : |s| ≤ k)
    (hchange : |t-s| + |h-k| ≤ e) : |t / h - s / k| ≤ osc e h := by
  unfold osc
  split
  · exact (abs_sub _ _).trans (by linarith only [ratio ht, ratio hs])
  next z =>
    have hp := lt_of_le_of_ne ((abs_nonneg _).trans ht) (Ne.symm z)
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    have eq : h * (t / h - s / k) = t - s - (h - k) * (s / k) := by
      rw [mul_sub, restore ht, sub_mul, restore hs]
      ring
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact le_trans (add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) (ratio hs)) _) hchange

private def cost (C e h t g : ℝ) := (g*(t/h))^2 + C * osc e h * g^2

private lemma cost_nn {C e h t g : ℝ} (hc : 0 ≤ C) (he : 0 ≤ e) (ht : |t| ≤ h) :
    0 ≤ cost C e h t g := by
  have hh := (abs_nonneg _).trans ht
  unfold cost osc
  split <;> positivity

private lemma cost_charge {C e h t g : ℝ} (hc : 0 ≤ C) (he : 0 ≤ e) (ht : |t| ≤ h) :
    h * cost C e h t g ≤ t * (g^2 * (t/h)) + C * e * g^2 := by
  have hosc : h * osc e h ≤ e := by
    unfold osc
    split
    next hz => simpa [hz]
    next hz => exact (mul_div_cancel₀ _ hz).le
  calc
    _ = (h * (t/h)) * (g^2 * (t/h)) + C * (h * osc e h) * g^2 := by unfold cost; ring
    _ ≤ _ := by
      rw [restore ht]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hosc hc)
        (sq_nonneg _))

private lemma young (a b u v : ℝ) :
    2 * a * b * (u + v) ≤ |b| * (2 * a^2 + u^2 + v^2) := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]
    nlinarith only [mul_nonneg hb (sq_nonneg (a-u)), mul_nonneg hb (sq_nonneg (a-v))]
  · rw [abs_of_nonpos hb]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg (a+u)),
      mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg (a+v))]

private lemma product (r g f x y : ℝ) {a b : ℝ} (ha : |x-y| ≤ a) (hb : |x-y| ≤ b) :
    2 * r * g * f * (x - y) ≤ |r| * (a * g^2 + b * f^2) := by
  calc
    _ ≤ |2 * r * g * f * (x-y)| := le_abs_self _
    _ = |r| * (|x-y| * (2 * |g| * |f|)) := by
      simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      ring
    _ ≤ |r| * (|x-y| * (g^2 + f^2)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      nlinarith only [sq_nonneg (|g|-|f|), sq_abs g, sq_abs f]
    _ ≤ _ := by
      rw [mul_add |x-y|]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hb (sq_nonneg _))) (abs_nonneg _)

private lemma pair_estimate {C e h k t s r : ℝ} (g f : ℝ) (hc : 0 ≤ C)
    (ht : |t| ≤ h) (hs : |s| ≤ k) (hr : |r| ≤ 2) (hchange : |t-s| + |h-k| ≤ e) :
    2 * C * (r * (g^2 * (t/h) - f^2 * (s/k))) ≤
      4 * C^2 * (g-f)^2 + |r| * (cost C e h t g + cost C e k s f) := by
  have ha := oscillation ht hs hchange
  have hb : |t / h - s / k| ≤ osc e k := by
    rw [abs_sub_comm]
    exact oscillation hs ht (by rw [abs_sub_comm s, abs_sub_comm k]; exact hchange)
  have h1 := young (C*(g-f)) r (g*(t/h)) (f*(s/k))
  have h2 := mul_le_mul_of_nonneg_left (product r g f _ _ ha hb) hc
  have h3 := mul_le_mul_of_nonneg_right hr (sq_nonneg (C*(g-f)))
  unfold cost
  linarith only [h1,h2,h3]

/-- Signed finite pairs. An edge z carries the two observations x z, y z,
their joint weight w z and a signed residual R z. In conditional resampling
z consists of an experiment and a pair in one conditional fibre. The first
identity expresses centring of the residual against the second observation.
The second inequality controls the total absolute residual incident to each
state. Both statements are in test-function form. No normalisation of μ or
of the pair measure is required. -/
theorem pairs {Ω Z : Type*} [Fintype Ω] [Fintype Z]
    (μ T H G : Ω → ℝ) (w R : Z → ℝ) (x y : Z → Ω) {C e : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hw : ∀ z, 0 ≤ w z)
    (hc : 0 < C) (he : 0 ≤ e) (ht : ∀ i, |T i| ≤ H i)
    (hr : ∀ z, |R z| ≤ 2)
    (hchange : ∀ z, |T (x z) - T (y z)| + |H (x z) - H (y z)| ≤ e)
    (hcenter : ∀ F : Ω → ℝ, ∑ z, w z * (R z * (F (x z) - F (y z))) =
      ∑ i, μ i * (T i * F i))
    (hload : ∀ F : Ω → ℝ, (∀ i, 0 ≤ F i) →
      ∑ z, w z * (|R z| * (F (x z) + F (y z))) ≤ C * ∑ i, μ i * (H i * F i)) :
    ∑ i, μ i * (G i ^ 2 * T i ^ 2 / H i) ≤
      C * (4 * ∑ z, w z * (G (x z) - G (y z)) ^ 2 + e * ∑ i, μ i * G i ^ 2) := by
  let L := fun i => G i ^ 2 * (T i / H i)
  let F := fun i => cost C e (H i) (T i) (G i)
  let X := ∑ i, μ i * (T i * L i)
  let M := ∑ i, μ i * G i ^ 2
  let D := ∑ z, w z * (G (x z) - G (y z)) ^ 2
  have hcost : ∑ i, μ i * (H i * F i) ≤ X + C * e * M := by
    unfold X M
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ ≤ μ i * (T i * L i + C * e * G i ^ 2) :=
        mul_le_mul_of_nonneg_left (cost_charge hc.le he (ht i)) (hμ i)
      _ = _ := by ring
  have hsum : 2 * C * X ≤ 4 * C ^ 2 * D +
      ∑ z, w z * (|R z| * (F (x z) + F (y z))) := by
    unfold X D
    rw [← hcenter L, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have hz := pair_estimate (G (x z)) (G (y z)) hc.le
      (ht (x z)) (ht (y z)) (hr z) (hchange z)
    rw [mul_left_comm (2*C) (w z), mul_left_comm (4*C^2) (w z), ← mul_add]
    exact mul_le_mul_of_nonneg_left hz (hw z)
  have hcharge := (hload F (fun i => cost_nn hc.le he (ht i))).trans
    (mul_le_mul_of_nonneg_left hcost hc.le)
  have target : X ≤ C * (4 * D + e * M) := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [hsum, hcharge]
  suffices ∑ i, μ i * (G i ^ 2 * T i ^ 2 / H i) = X by exact this.le.trans target
  apply Finset.sum_congr rfl
  intro i _
  unfold L
  ring

section Conditional

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Expectation on a single conditional fibre. -/
def avg (p A : J → ℝ) : ℝ := ∑ j, p j * A j

private lemma tensor (p A B : J → ℝ) :
    ∑ j, ∑ k, (p j * p k) * (A j * B k) = avg p A * avg p B := by
  unfold avg
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma split2 (p A B D E : J → ℝ) (g : J → J → ℝ)
    (hid : ∀ j k, g j k = A j * B k + D j * E k) :
    ∑ j, ∑ k, (p j * p k) * g j k = avg p A * avg p B + avg p D * avg p E := by
  rw [← tensor, ← tensor, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [hid, mul_add]

private lemma constant (p : J → ℝ) (hp : ∑ j, p j = 1) :
    avg p (fun _ => 1) = 1 := by simp [avg, hp]

private lemma center_pair (p R f : J → ℝ) (hp : ∑ j, p j = 1) (hR : avg p R = 0) :
    ∑ j, ∑ k, (p j * p k) * (R j * (f j - f k)) = avg p (fun j => R j * f j) := by
  rw [split2 p (fun j => R j * f j) (fun _ => 1) R (fun k => -f k) _ (by intros; ring),
    constant p hp, hR]
  ring

private lemma load_pair (p A f : J → ℝ) (hp : ∑ j, p j = 1) :
    ∑ j, ∑ k, (p j * p k) * (A j * (f j + f k)) =
    avg p (fun j => (A j + avg p A) * f j) := by
  rw [split2 p (fun j => A j * f j) (fun _ => 1) A f _ (by intros; ring), constant p hp,
    mul_one]
  change (∑ j, p j * (A j * f j)) + avg p A * (∑ j, p j * f j) = _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma variance_pair (p g : J → ℝ) (hp : ∑ j, p j = 1) :
    ∑ j, ∑ k, (p j * p k) * (g j - g k)^2 =
      2 * avg p (fun j => (g j - avg p g)^2) := by
  let u j := g j - avg p g
  have hu : avg p u = 0 := by
    change ∑ j, p j * (g j - avg p g) = 0
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul, avg]
    ring
  have hsplit : ∀ j k, (g j - g k)^2 =
      u j ^ 2 * 1 + 1 * u k ^ 2 - 2 * (u j * u k) := by
    intro j k
    unfold u
    ring
  calc
    _ = (∑ j, ∑ k, (p j * p k) * (u j ^ 2 * 1 + 1 * u k ^ 2)) -
        2 * ∑ j, ∑ k, (p j * p k) * (u j * u k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hsplit]
      ring
    _ = _ := by
      rw [split2 p (fun j => u j ^ 2) (fun _ => 1) (fun _ => 1) (fun k => u k ^ 2)
        _ (by intros; rfl), tensor, hu, constant p hp]
      change _ = 2 * avg p (fun j => u j ^ 2)
      ring

private lemma joint (a : I → ℝ) (p : I → J → ℝ) (f : I → J → J → ℝ) :
    ∑ z : I × J × J, (a z.1 * (p z.1 z.2.1 * p z.1 z.2.2)) * f z.1 z.2.1 z.2.2 =
      ∑ i, a i * ∑ j, ∑ k, (p i j * p i k) * f i j k := by
  simp only [Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- The scalar relative estimate. Index i specifies an experiment AND a
conditional fibre. Its nonnegative weight a i includes the fibre mass.
Write X i j for observation j on that fibre, with probability p i j.
Indices may be reused across fibres and zero-probability slots may be
filled with duplicates of an observation in the same fibre.

The identity hmean defines T as the average residual at each observation
in weak form. The bound hload is the hypothesis on the average of the
absolute residual plus its conditional expectation, also in weak form.
The conclusion uses ordinary conditional variance, with no pairs left. -/
theorem resample {Ω : Type*} [Fintype Ω] (μ T H G : Ω → ℝ)
    (a : I → ℝ) (p R : I → J → ℝ) (X : I → J → Ω) {C e : ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    (hc : 0 < C) (he : 0 ≤ e) (ht : ∀ x, |T x| ≤ H x)
    (hr : ∀ i j, |R i j| ≤ 2) (hzero : ∀ i, avg (p i) (R i) = 0)
    (hchange : ∀ i j k, |T (X i j) - T (X i k)| + |H (X i j) - H (X i k)| ≤ e)
    (hmean : ∀ F : Ω → ℝ, ∑ i, a i * avg (p i) (fun j => R i j * F (X i j)) =
      ∑ x, μ x * (T x * F x))
    (hload : ∀ F : Ω → ℝ, (∀ x, 0 ≤ F x) →
      ∑ i, a i * avg (p i) (fun j => (|R i j| + avg (p i) (fun k => |R i k|)) *
        F (X i j)) ≤ C * ∑ x, μ x * (H x * F x)) :
    ∑ x, μ x * (G x ^ 2 * T x ^ 2 / H x) ≤
      C * (8 * ∑ i, a i * avg (p i) (fun j =>
        (G (X i j) - avg (p i) (fun k => G (X i k))) ^ 2) + e * ∑ x, μ x * G x ^ 2) := by
  let w := fun z : I × J × J => a z.1 * (p z.1 z.2.1 * p z.1 z.2.2)
  let r := fun z : I × J × J => R z.1 z.2.1
  let x := fun z : I × J × J => X z.1 z.2.1
  let y := fun z : I × J × J => X z.1 z.2.2
  have hw (z : I × J × J) : 0 ≤ w z :=
    mul_nonneg (ha _) (mul_nonneg (hp _ _) (hp _ _))
  have center (F : Ω → ℝ) :
      ∑ z, w z * (r z * (F (x z) - F (y z))) = ∑ u, μ u * (T u * F u) := by
    refine (joint a p (fun i j k => R i j * (F (X i j) - F (X i k)))).trans ?_
    rw [← hmean F]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (a i * ·) (center_pair (p i) (R i) (fun j => F (X i j))
      (hsum i) (hzero i))
  have load (F : Ω → ℝ) (hF : ∀ u, 0 ≤ F u) :
      ∑ z, w z * (|r z| * (F (x z) + F (y z))) ≤ C * ∑ u, μ u * (H u * F u) := by
    apply le_trans _ (hload F hF)
    apply le_of_eq
    refine (joint a p (fun i j k => |R i j| * (F (X i j) + F (X i k)))).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (a i * ·) (load_pair (p i) (fun j => |R i j|) (fun j => F (X i j))
      (hsum i))
  have var : ∑ z, w z * (G (x z) - G (y z)) ^ 2 =
      2 * ∑ i, a i * avg (p i) (fun j =>
        (G (X i j) - avg (p i) (fun k => G (X i k))) ^ 2) := by
    refine (joint a p (fun i j k => (G (X i j) - G (X i k)) ^ 2)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm 2]
    exact congrArg (a i * ·) (variance_pair (p i) (fun j => G (X i j)) (hsum i))
  have h := pairs μ T H G w r x y hμ hw hc he ht
    (fun z => hr z.1 z.2.1) (fun z => hchange z.1 z.2.1 z.2.2) center load
  rw [var, ← mul_assoc (4 : ℝ) 2, show (4 : ℝ) * 2 = 8 by norm_num] at h
  exact h

/-- The signed test on a single fibre, centred at its mean. -/
def residual (p Y : J → ℝ) (j : J) := Y j - avg p Y

/-- The corresponding nonnegative test, with a plus sign. -/
def height (p Y : J → ℝ) (j : J) := Y j + avg p Y

private lemma avg_mono {p f g : J → ℝ} (hp : ∀ j, 0 ≤ p j) (h : ∀ j, f j ≤ g j) :
    avg p f ≤ avg p g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hp j)

private lemma avg_scale (p f : J → ℝ) (r : ℝ) :
    avg p (fun j => r * f j) = r * avg p f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma residual_zero (p Y : J → ℝ) (hs : ∑ j, p j = 1) :
    avg p (residual p Y) = 0 := by
  simp only [avg, residual, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
    one_mul, sub_self]

private lemma residual_bounds {p Y : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hY : ∀ j, 0 ≤ Y j) (j : J) :
    |residual p Y j| ≤ height p Y j := by
  have hav : 0 ≤ avg p Y := Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hY k)
  unfold residual height
  exact abs_le.mpr ⟨by linarith only [hY j], by linarith only [hav]⟩

private lemma residual_load {p Y : J → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (hY : ∀ j, 0 ≤ Y j) (j : J) :
    |residual p Y j| + avg p (fun k => |residual p Y k|) ≤ 3 * height p Y j := by
  have hdom := residual_bounds hp hY
  have hv : avg p (height p Y) = avg p Y + avg p Y := by
    simp only [avg, height, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  have hle : avg p (fun k => |residual p Y k|) ≤ avg p Y + avg p Y :=
    (avg_mono hp hdom).trans hv.le
  have h : height p Y j = Y j + avg p Y := rfl
  linarith only [hdom j, hle, h, hY j]

private lemma test_bound {p Y F : J → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hY : ∀ j, 0 ≤ Y j) (hF : ∀ j, 0 ≤ F j) :
    |avg p (fun j => residual p Y j * F j)| ≤ avg p (fun j => height p Y j * F j) := by
  unfold avg
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_mul, abs_of_nonneg (hp j), abs_of_nonneg (hF j)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (residual_bounds hp hY _) (hF j)) (hp j)

/-- For tests Y in [0,1], set T to the aggregate of Y minus the
conditional mean, and H to the aggregate of Y plus that mean. The two
identities state precisely those definitions after weighting by the
reference measure. This version restricts Ω to its positive support.
It derives centring, pointwise domination and the load bound with C = 3.
No lower bound on individual heights is required. -/
theorem nonnegative {Ω : Type*} [Fintype Ω] (μ T H G : Ω → ℝ)
    (a : I → ℝ) (p Y : I → J → ℝ) (X : I → J → Ω) {e : ℝ}
    (hμ : ∀ x, 0 < μ x) (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    (he : 0 ≤ e) (hY : ∀ i j, 0 ≤ Y i j) (hY' : ∀ i j, Y i j ≤ 1)
    (hchange : ∀ i j k, |T (X i j) - T (X i k)| + |H (X i j) - H (X i k)| ≤ e)
    (hmean : ∀ F : Ω → ℝ, ∑ i, a i * avg (p i) (fun j =>
      residual (p i) (Y i) j * F (X i j)) = ∑ x, μ x * (T x * F x))
    (hheight : ∀ F : Ω → ℝ, ∑ i, a i * avg (p i) (fun j =>
      height (p i) (Y i) j * F (X i j)) = ∑ x, μ x * (H x * F x)) :
    ∑ x, μ x * (G x ^ 2 * T x ^ 2 / H x) ≤
      3 * (8 * ∑ i, a i * avg (p i) (fun j =>
        (G (X i j) - avg (p i) (fun k => G (X i k))) ^ 2) + e * ∑ x, μ x * G x ^ 2) := by
  classical
  have bound (F : Ω → ℝ) (hF : ∀ x, 0 ≤ F x) :
      |∑ x, μ x * (T x * F x)| ≤ ∑ x, μ x * (H x * F x) := by
    rw [← hmean F, ← hheight F]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (ha i)]
    exact mul_le_mul_of_nonneg_left
      (test_bound (hp i) (hY i) (fun j => hF (X i j))) (ha i)
  have ht (x : Ω) : |T x| ≤ H x := by
    have hx := bound (fun y => if x = y then 1 else 0) (by intro y; split <;> norm_num)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, abs_mul, abs_of_pos (hμ x)] at hx
    exact le_of_mul_le_mul_left hx (hμ x)
  apply resample μ T H G a p (fun i => residual (p i) (Y i)) X
    (fun x => (hμ x).le) ha hp hsum (by norm_num) he ht _ _ hchange hmean
  · intro F hF
    rw [← hheight F, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm (3 : ℝ) (a i), ← avg_scale (p i) _ 3]
    apply mul_le_mul_of_nonneg_left _ (ha i)
    apply avg_mono (hp i)
    intro j
    rw [← mul_assoc (3 : ℝ)]
    exact mul_le_mul_of_nonneg_right (residual_load (hp i) (hsum i) (hY i) j)
      (hF (X i j))
  · intro i j
    apply le_trans (residual_bounds (hp i) (hY i) j)
    have hav : avg (p i) (Y i) ≤ 1 :=
      (avg_mono (hp i) (g := fun _ => 1) (hY' i)).trans (constant (p i) (hsum i)).le
    unfold height
    linarith only [hY' i j, hav]
  · intro i
    exact residual_zero _ _ (hsum i)

end Conditional

#print axioms pairs
#print axioms resample
#print axioms nonnegative

end PaperB.Relative
