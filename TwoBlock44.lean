module
public import Mathlib

@[expose] public section

/-!
# Two-block variance and separated covariance decay (finite, abstract)

Abstract finite form of Apart.md §§1–2. Functions are `Ω → ℝ` on a finite type,
with the counting inner product `ip u v = ∑ ω, u ω * v ω` (for the uniform law on
`Ω` this is `|Ω|` times the `L²(μ)` product, and every inequality below is
invariant under that rescaling).

* `P`, `Q` are conditional expectations (`IsCondExp`: self-adjoint, idempotent):
  resampling the left and the right block.
* `L`, `R` are the two halves of `A = L + R`, with `P * L = 0`, `Q * R = 0`.
* `Admits L R K u`: `u = A g` with `‖L g‖², ‖R g‖² ≤ K ‖u‖²`.

Results:
1. `two_block_poincare`: `‖u‖² ≤ 2K (‖u - P u‖² + ‖u - Q u‖²)` (finite Cauchy–Schwarz).
2. `contraction`: for `B = (P + Q)/2`, `‖B u‖² ≤ (1 - 1/(4K)) ‖u‖²`.
3. `telescope`: if `⟨B^j f - P B^j f, h⟩ = ⟨B^j f - Q B^j f, h⟩ = 0` for `j < m`
   then `⟨B^m f, h⟩ = ⟨f, h⟩`.
4. `decay_fixed`, `decay_fixed_sqrt`, `decay_fixed_exp`: for fixed `f, h`,
   `⟨f,h⟩² ≤ (1 - 1/(4K))^m ‖f‖² ‖h‖²`, `|⟨f,h⟩| ≤ (1 - 1/(4K))^(m/2) ‖f‖ ‖h‖`,
   `|⟨f,h⟩| ≤ exp(-m/(8K)) ‖f‖ ‖h‖`.
5. `condCov`, `mean_condCov`: the separation hypothesis is the vanishing of the
   averaged conditional covariance; `decay_global` states the decay with
   pointwise vanishing conditional covariances and a Poincaré representation for
   every centred function.
6. `prodMean_mul`, `prodCondExp_condCov`: under a product law of two
   independently redrawn components (given the exterior), the conditional
   covariance of a function of the first component and a function of the second
   vanishes identically.
-/

noncomputable section
open Finset

namespace TwoBlock44

variable {Ω : Type*} [Fintype Ω]

/-! ## Finite inner product -/

def ip (u v : Ω → ℝ) : ℝ := ∑ ω, u ω * v ω

def nsq (u : Ω → ℝ) : ℝ := ip u u

def one : Ω → ℝ := fun _ => 1

lemma ip_comm (u v : Ω → ℝ) : ip u v = ip v u := by
  simp only [ip, mul_comm]

lemma ip_add_left (u v w : Ω → ℝ) : ip (u + v) w = ip u w + ip v w := by
  simp only [ip, Pi.add_apply, add_mul, sum_add_distrib]

lemma ip_add_right (u v w : Ω → ℝ) : ip u (v + w) = ip u v + ip u w := by
  simp only [ip, Pi.add_apply, mul_add, sum_add_distrib]

lemma ip_sub_left (u v w : Ω → ℝ) : ip (u - v) w = ip u w - ip v w := by
  simp only [ip, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma ip_sub_right (u v w : Ω → ℝ) : ip u (v - w) = ip u v - ip u w := by
  simp only [ip, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma ip_zero_right (u : Ω → ℝ) : ip u 0 = 0 := by
  simp [ip]

lemma nsq_nonneg (u : Ω → ℝ) : 0 ≤ nsq u :=
  sum_nonneg fun ω _ => mul_self_nonneg (u ω)

/-- Finite Cauchy–Schwarz. -/
lemma cs (u v : Ω → ℝ) : ip u v ^ 2 ≤ nsq u * nsq v := by
  have := sum_mul_sq_le_sq_mul_sq univ u v
  simpa only [ip, nsq, sq] using this

/-- `‖(x + y)/2‖² ≤ (‖x‖² + ‖y‖²)/2`. -/
lemma nsq_half_add_le (x y : Ω → ℝ) :
    nsq ((1 / 2 : ℝ) • (x + y)) ≤ (nsq x + nsq y) / 2 := by
  have e : (nsq x + nsq y) / 2 = ∑ ω, (x ω * x ω + y ω * y ω) / 2 := by
    simp only [nsq, ip]
    rw [← sum_add_distrib, sum_div]
  rw [e]
  refine sum_le_sum fun ω _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  nlinarith [sq_nonneg (x ω - y ω)]

/-! ## Conditional expectations -/

abbrev Op (Ω : Type*) := Module.End ℝ (Ω → ℝ)

/-- A conditional expectation for the counting measure: self-adjoint and idempotent. -/
structure IsCondExp (P : Op Ω) : Prop where
  symm : ∀ u v, ip (P u) v = ip u (P v)
  idem : ∀ u, P (P u) = P u

lemma IsCondExp.nsq_apply {P : Op Ω} (hP : IsCondExp P) (u : Ω → ℝ) :
    nsq (P u) = ip u (P u) := by
  rw [nsq, hP.symm, hP.idem]

/-- Pythagoras: `‖u - P u‖² = ‖u‖² - ‖P u‖²`. -/
lemma IsCondExp.nsq_sub {P : Op Ω} (hP : IsCondExp P) (u : Ω → ℝ) :
    nsq (u - P u) = nsq u - nsq (P u) := by
  have h1 : ip (P u) u = ip u (P u) := ip_comm _ _
  have h2 := hP.nsq_apply u
  simp only [nsq] at h2 ⊢
  rw [ip_sub_left, ip_sub_right, ip_sub_right, h1, h2]
  ring

/-! ## 1. Two-block Poincaré -/

/-- Vector form: `u = ℓ + r`, `P ℓ = 0`, `Q r = 0`, both pieces controlled by `K ‖u‖²`. -/
theorem two_block_poincare_vec {P Q : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    {K : ℝ} (hK : 0 ≤ K) (u ℓ r : Ω → ℝ) (hu : u = ℓ + r) (hℓ : P ℓ = 0) (hr : Q r = 0)
    (bℓ : nsq ℓ ≤ K * nsq u) (br : nsq r ≤ K * nsq u) :
    nsq u ≤ 2 * K * (nsq (u - P u) + nsq (u - Q u)) := by
  -- `⟨u, ℓ⟩ = ⟨u - P u, ℓ⟩` because `ℓ` has conditional mean zero
  have e1 : ip u ℓ = ip (u - P u) ℓ := by
    rw [ip_sub_left, hP.symm, hℓ, ip_zero_right, sub_zero]
  have e2 : ip u r = ip (u - Q u) r := by
    rw [ip_sub_left, hQ.symm, hr, ip_zero_right, sub_zero]
  have hN : nsq u = ip (u - P u) ℓ + ip (u - Q u) r := by
    have : nsq u = ip u (ℓ + r) := by rw [nsq, ← hu]
    rw [this, ip_add_right, e1, e2]
  have c1 : ip (u - P u) ℓ ^ 2 ≤ nsq (u - P u) * (K * nsq u) :=
    (cs _ _).trans (mul_le_mul_of_nonneg_left bℓ (nsq_nonneg _))
  have c2 : ip (u - Q u) r ^ 2 ≤ nsq (u - Q u) * (K * nsq u) :=
    (cs _ _).trans (mul_le_mul_of_nonneg_left br (nsq_nonneg _))
  set N := nsq u
  set a := nsq (u - P u)
  set b := nsq (u - Q u)
  set x := ip (u - P u) ℓ
  set y := ip (u - Q u) r
  have hN0 : 0 ≤ N := nsq_nonneg u
  have ha : 0 ≤ a := nsq_nonneg _
  have hb : 0 ≤ b := nsq_nonneg _
  have hsq : N * N ≤ 2 * (x ^ 2 + y ^ 2) := by
    rw [hN]; nlinarith [sq_nonneg (x - y)]
  have key : N * N ≤ N * (2 * K * (a + b)) := by nlinarith
  rcases hN0.lt_or_eq with hpos | hzero
  · exact le_of_mul_le_mul_left key hpos
  · rw [← hzero]; positivity

/-- A centred function written as `u = A g`, `A = L + R`, with both halves controlled. -/
def Admits (L R : Op Ω) (K : ℝ) (u : Ω → ℝ) : Prop :=
  ∃ g, u = (L + R) g ∧ nsq (L g) ≤ K * nsq u ∧ nsq (R g) ≤ K * nsq u

theorem two_block_poincare {P Q L R : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (hPL : P * L = 0) (hQR : Q * R = 0) {K : ℝ} (hK : 0 ≤ K) {u : Ω → ℝ}
    (hu : Admits L R K u) :
    nsq u ≤ 2 * K * (nsq (u - P u) + nsq (u - Q u)) := by
  obtain ⟨g, hg, bL, bR⟩ := hu
  refine two_block_poincare_vec hP hQ hK u (L g) (R g) hg ?_ ?_ bL bR
  · rw [← Module.End.mul_apply, hPL, LinearMap.zero_apply]
  · rw [← Module.End.mul_apply, hQR, LinearMap.zero_apply]

/-! ## 2. Contraction by `B = (P + Q)/2` -/

def avg (P Q : Op Ω) : Op Ω := (1 / 2 : ℝ) • (P + Q)

omit [Fintype Ω] in
lemma avg_apply (P Q : Op Ω) (u : Ω → ℝ) : avg P Q u = (1 / 2 : ℝ) • (P u + Q u) := rfl

/-- Positivity: `⟨u, B u⟩ = (‖P u‖² + ‖Q u‖²)/2 ≥ 0`. -/
lemma avg_pos {P Q : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q) (u : Ω → ℝ) :
    0 ≤ ip u (avg P Q u) := by
  have : ip u (avg P Q u) = (nsq (P u) + nsq (Q u)) / 2 := by
    rw [hP.nsq_apply, hQ.nsq_apply, avg_apply]
    simp only [ip, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun ω _ => by ring
  rw [this]; exact div_nonneg (add_nonneg (nsq_nonneg _) (nsq_nonneg _)) zero_le_two

/-- `‖B u‖² ≤ (‖P u‖² + ‖Q u‖²)/2 = ⟨u, B u⟩ ≤ (1 - 1/(4K)) ‖u‖²`. -/
theorem contraction {P Q L R : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (hPL : P * L = 0) (hQR : Q * R = 0) {K : ℝ} (hK : 0 < K) {u : Ω → ℝ}
    (hu : Admits L R K u) :
    nsq (avg P Q u) ≤ (1 - 1 / (4 * K)) * nsq u := by
  have poin := two_block_poincare hP hQ hPL hQR hK.le hu
  rw [hP.nsq_sub, hQ.nsq_sub] at poin
  have step : nsq u / (4 * K) ≤ nsq u - (nsq (P u) + nsq (Q u)) / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc nsq (avg P Q u) ≤ (nsq (P u) + nsq (Q u)) / 2 := nsq_half_add_le _ _
    _ ≤ nsq u - nsq u / (4 * K) := by linarith
    _ = (1 - 1 / (4 * K)) * nsq u := by ring

/-- Iterated contraction, assuming the representation along the orbit. -/
theorem contraction_iter {P Q L R : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (hPL : P * L = 0) (hQR : Q * R = 0) {K : ℝ} (hK : 1 / 4 ≤ K) (f : Ω → ℝ) (m : ℕ)
    (hrep : ∀ j < m, Admits L R K ((avg P Q ^ j) f)) :
    nsq ((avg P Q ^ m) f) ≤ (1 - 1 / (4 * K)) ^ m * nsq f := by
  have hK0 : 0 < K := by linarith
  have hlam : 0 ≤ 1 - 1 / (4 * K) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun j hj => hrep j (Nat.lt_succ_of_lt hj)
    have c := contraction hP hQ hPL hQR hK0 (hrep m (Nat.lt_succ_self m))
    rw [pow_succ', Module.End.mul_apply]
    calc nsq (avg P Q ((avg P Q ^ m) f))
        ≤ (1 - 1 / (4 * K)) * nsq ((avg P Q ^ m) f) := c
      _ ≤ (1 - 1 / (4 * K)) * ((1 - 1 / (4 * K)) ^ m * nsq f) :=
          mul_le_mul_of_nonneg_left ih' hlam
      _ = (1 - 1 / (4 * K)) ^ (m + 1) * nsq f := by ring

/-- The constant `K` is at least `1/4` as soon as one nonzero function is admissible. -/
lemma quarter_le_K {P Q L R : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (hPL : P * L = 0) (hQR : Q * R = 0) {K : ℝ} (hK : 0 ≤ K) {u : Ω → ℝ}
    (hu : Admits L R K u) (hne : 0 < nsq u) : 1 / 4 ≤ K := by
  have poin := two_block_poincare hP hQ hPL hQR hK hu
  rw [hP.nsq_sub, hQ.nsq_sub] at poin
  have := nsq_nonneg (P u)
  have := nsq_nonneg (Q u)
  nlinarith

/-! ## 3. Telescoping across separated layers -/

lemma avg_ip_eq (P Q : Op Ω) (u h : Ω → ℝ)
    (hp : ip (u - P u) h = 0) (hq : ip (u - Q u) h = 0) :
    ip (avg P Q u) h = ip u h := by
  rw [ip_sub_left] at hp hq
  have : ip (avg P Q u) h = (ip (P u) h + ip (Q u) h) / 2 := by
    simp only [ip, avg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun ω _ => by ring
  rw [this]; linarith

/-- Layer separation of `f` (through its first `m` iterates) from `h`: the averaged
conditional covariances given either block vanish. -/
def Separated (P Q : Op Ω) (f h : Ω → ℝ) (m : ℕ) : Prop :=
  ∀ j < m, ip ((avg P Q ^ j) f - P ((avg P Q ^ j) f)) h = 0 ∧
           ip ((avg P Q ^ j) f - Q ((avg P Q ^ j) f)) h = 0

theorem telescope (P Q : Op Ω) (f h : Ω → ℝ) (m : ℕ) (hs : Separated P Q f h m) :
    ip ((avg P Q ^ m) f) h = ip f h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply,
      avg_ip_eq P Q _ h (hs m (Nat.lt_succ_self m)).1 (hs m (Nat.lt_succ_self m)).2]
    exact ih fun j hj => hs j (Nat.lt_succ_of_lt hj)

/-! ## 4. Covariance decay for fixed `f, h` -/

theorem decay_fixed {P Q L R : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (hPL : P * L = 0) (hQR : Q * R = 0) {K : ℝ} (hK : 1 / 4 ≤ K) (f h : Ω → ℝ) (m : ℕ)
    (hrep : ∀ j < m, Admits L R K ((avg P Q ^ j) f)) (hs : Separated P Q f h m) :
    ip f h ^ 2 ≤ (1 - 1 / (4 * K)) ^ m * nsq f * nsq h := by
  rw [← telescope P Q f h m hs]
  calc _ ≤ nsq ((avg P Q ^ m) f) * nsq h := cs _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (contraction_iter hP hQ hPL hQR hK f m hrep) (nsq_nonneg h)

/-- The coefficient `(1 - 1/(4K))^(m/2)`. -/
theorem decay_fixed_sqrt {P Q L R : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (hPL : P * L = 0) (hQR : Q * R = 0) {K : ℝ} (hK : 1 / 4 ≤ K) (f h : Ω → ℝ) (m : ℕ)
    (hrep : ∀ j < m, Admits L R K ((avg P Q ^ j) f)) (hs : Separated P Q f h m) :
    |ip f h| ≤ (1 - 1 / (4 * K)) ^ ((m : ℝ) / 2) * Real.sqrt (nsq f) * Real.sqrt (nsq h) := by
  have hK0 : 0 < K := by linarith
  have hlam : 0 ≤ 1 - 1 / (4 * K) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have e : (1 - 1 / (4 * K)) ^ ((m : ℝ) / 2) * Real.sqrt (nsq f) * Real.sqrt (nsq h)
      = Real.sqrt ((1 - 1 / (4 * K)) ^ m * nsq f * nsq h) := by
    rw [Real.sqrt_mul (mul_nonneg (pow_nonneg hlam m) (nsq_nonneg f)),
      Real.sqrt_mul (pow_nonneg hlam m)]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam]
    congr 1; ring
  rw [e]
  exact Real.abs_le_sqrt (decay_fixed hP hQ hPL hQR hK f h m hrep hs)

/-- Exponential form via `1 - x ≤ exp (-x)`. -/
theorem decay_fixed_exp {P Q L R : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (hPL : P * L = 0) (hQR : Q * R = 0) {K : ℝ} (hK : 1 / 4 ≤ K) (f h : Ω → ℝ) (m : ℕ)
    (hrep : ∀ j < m, Admits L R K ((avg P Q ^ j) f)) (hs : Separated P Q f h m) :
    |ip f h| ≤ Real.exp (-(m : ℝ) / (8 * K)) * Real.sqrt (nsq f) * Real.sqrt (nsq h) := by
  have hK0 : 0 < K := by linarith
  have hlam : 0 ≤ 1 - 1 / (4 * K) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hlamexp : 1 - 1 / (4 * K) ≤ Real.exp (-(1 / (4 * K))) := by
    linarith [Real.add_one_le_exp (-(1 / (4 * K)))]
  have hpow : (1 - 1 / (4 * K)) ^ m ≤ Real.exp (-(m : ℝ) / (8 * K)) ^ 2 := by
    calc _ ≤ Real.exp (-(1 / (4 * K))) ^ m := pow_le_pow_left₀ hlam hlamexp m
      _ = Real.exp (-(m : ℝ) / (8 * K)) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; push_cast; field_simp; ring
  have hsq : ip f h ^ 2 ≤
      (Real.exp (-(m : ℝ) / (8 * K)) * Real.sqrt (nsq f) * Real.sqrt (nsq h)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (nsq_nonneg f), Real.sq_sqrt (nsq_nonneg h)]
    calc _ ≤ _ := decay_fixed hP hQ hPL hQR hK f h m hrep hs
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (nsq_nonneg f)) (nsq_nonneg h)
  rw [← sq_abs] at hsq
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 hsq

/-! ## 5. Conditional covariances and the global statement -/

/-- Conditional covariance given the exterior of the resampled block. -/
def condCov (P : Op Ω) (u h : Ω → ℝ) : Ω → ℝ := P (u * h) - P u * P h

/-- Its total mean is `⟨u - P u, h⟩`. -/
lemma mean_condCov {P : Op Ω} (hP : IsCondExp P) (h1 : P one = one) (u h : Ω → ℝ) :
    ip one (condCov P u h) = ip (u - P u) h := by
  have a : ip one (P (u * h)) = ip u h := by
    rw [← hP.symm, h1]; simp [ip, one]
  have b : ip one (P u * P h) = ip (P u) h := by
    have : ip one (P u * P h) = ip (P u) (P h) := by simp [ip, one]
    rw [this, ← hP.symm, hP.idem]
  rw [condCov, ip_sub_right, a, b, ip_sub_left]

lemma separated_of_condCov {P Q : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (h1P : P one = one) (h1Q : Q one = one) (f h : Ω → ℝ) (m : ℕ)
    (hsP : ∀ j < m, condCov P ((avg P Q ^ j) f) h = 0)
    (hsQ : ∀ j < m, condCov Q ((avg P Q ^ j) f) h = 0) : Separated P Q f h m :=
  fun j hj => ⟨by rw [← mean_condCov hP h1P, hsP j hj, ip_zero_right],
               by rw [← mean_condCov hQ h1Q, hsQ j hj, ip_zero_right]⟩

lemma centred_iter {P Q : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (h1P : P one = one) (h1Q : Q one = one) (f : Ω → ℝ) (hf : ip f one = 0) (j : ℕ) :
    ip ((avg P Q ^ j) f) one = 0 := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hp : ip ((avg P Q ^ j) f - P ((avg P Q ^ j) f)) one = 0 := by
      rw [ip_sub_left, hP.symm, h1P, ih, sub_zero]
    have hq : ip ((avg P Q ^ j) f - Q ((avg P Q ^ j) f)) one = 0 := by
      rw [ip_sub_left, hQ.symm, h1Q, ih, sub_zero]
    rw [avg_ip_eq P Q _ one hp hq, ih]

/-- Global form: every centred function has a Poincaré representation, `P, Q` fix
constants, and the conditional covariances between the iterates `B^j f` (`j < m`) and
`h` vanish pointwise. Then `⟨f,h⟩² ≤ (1 - 1/(4K))^m ‖f‖² ‖h‖²` for centred `f`. -/
theorem decay_global {P Q L R : Op Ω} (hP : IsCondExp P) (hQ : IsCondExp Q)
    (h1P : P one = one) (h1Q : Q one = one) (hPL : P * L = 0) (hQR : Q * R = 0)
    {K : ℝ} (hK : 1 / 4 ≤ K) (hrep : ∀ u, ip u one = 0 → Admits L R K u)
    (f h : Ω → ℝ) (hf : ip f one = 0) (m : ℕ)
    (hsP : ∀ j < m, condCov P ((avg P Q ^ j) f) h = 0)
    (hsQ : ∀ j < m, condCov Q ((avg P Q ^ j) f) h = 0) :
    ip f h ^ 2 ≤ (1 - 1 / (4 * K)) ^ m * nsq f * nsq h :=
  decay_fixed hP hQ hPL hQR hK f h m
    (fun j _ => hrep _ (centred_iter hP hQ h1P h1Q f hf j))
    (separated_of_condCov hP hQ h1P h1Q f h m hsP hsQ)

/-! ## 6. Product law of two independently redrawn components

Given the exterior `e`, the updated part splits into a component `x` meeting the
support of `u` and a disjoint component `y` meeting the support of `h`, redrawn
independently with (unnormalised) weights `a e x`, `b e y` (for the uniform colouring
law these are indicators of the feasible fibres). The conditional expectation is
`prodCondExp`, and the conditional covariance of `u(e,x)` and `h(e,y)` vanishes. -/

section Product

variable {E X Y : Type*} [Fintype X] [Fintype Y]

def prodMean (a : X → ℝ) (b : Y → ℝ) (F : X → Y → ℝ) : ℝ :=
  (∑ x, ∑ y, a x * b y * F x y) / ((∑ x, a x) * ∑ y, b y)

lemma prodMean_mul (a : X → ℝ) (b : Y → ℝ) (u : X → ℝ) (v : Y → ℝ)
    (ha : ∑ x, a x ≠ 0) (hb : ∑ y, b y ≠ 0) :
    prodMean a b (fun x y => u x * v y) =
      prodMean a b (fun x _ => u x) * prodMean a b (fun _ y => v y) := by
  have s1 : ∑ x, ∑ y, a x * b y * (u x * v y) = (∑ x, a x * u x) * ∑ y, b y * v y := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have s2 : ∑ x, ∑ y, a x * b y * u x = (∑ x, a x * u x) * ∑ y, b y := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have s3 : ∑ x, ∑ y, a x * b y * v y = (∑ x, a x) * ∑ y, b y * v y := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [prodMean]
  rw [s1, s2, s3]
  field_simp

def prodCondExp (a : E → X → ℝ) (b : E → Y → ℝ) (F : E × X × Y → ℝ) : E × X × Y → ℝ :=
  fun ω => prodMean (a ω.1) (b ω.1) (fun x y => F (ω.1, x, y))

/-- Zero conditional covariance under the product law: pointwise in the exterior,
`E[u h | e] = E[u | e] E[h | e]`. -/
theorem prodCondExp_condCov (a : E → X → ℝ) (b : E → Y → ℝ)
    (ha : ∀ e, ∑ x, a e x ≠ 0) (hb : ∀ e, ∑ y, b e y ≠ 0)
    (u : E → X → ℝ) (v : E → Y → ℝ) :
    prodCondExp a b (fun ω => u ω.1 ω.2.1 * v ω.1 ω.2.2) -
      prodCondExp a b (fun ω => u ω.1 ω.2.1) * prodCondExp a b (fun ω => v ω.1 ω.2.2) = 0 := by
  funext ω
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply, prodCondExp]
  rw [prodMean_mul _ _ _ _ (ha _) (hb _), sub_self]

end Product

end TwoBlock44

#print axioms TwoBlock44.two_block_poincare
#print axioms TwoBlock44.contraction
#print axioms TwoBlock44.contraction_iter
#print axioms TwoBlock44.telescope
#print axioms TwoBlock44.decay_fixed
#print axioms TwoBlock44.decay_fixed_sqrt
#print axioms TwoBlock44.decay_fixed_exp
#print axioms TwoBlock44.decay_global
#print axioms TwoBlock44.prodCondExp_condCov
