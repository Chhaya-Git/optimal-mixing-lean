module
public import Root44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Marked44: the marked-site test after `eq:cap` (`Sweep.tex`, lines 150 to the end)

Ordinary case, uniform measure, arbitrary site lists `L`, root `g`, independent `A ⊆ G.nb g`.
The conditional law of the available list at the root after the redraw at `A` is the coupon run
`qs L m A s` (the uniform draws on the effective lists, enumerated by `A.toList`, as in
`Draw44.expect_run`) started from `rootSet L m A s g` of `Root44`.

Coupon tails (`Coupon.lower_tail`, `1 - e^{-r} ≥ r/(1+r)`):
* `one_sub_exp_neg_ge`, `one_sub_exp_neg_ge'` : `r/(1+r) ≤ 1 - e^{-r}` and `r - r² ≤ 1 - e^{-r}`.
* `tail_frac` : rate `δ/2`; for `0 ≤ δ ≤ 1` and `0 ≤ Z₀ ≤ ∑ miss`,
                `P(count ≤ (1-δ) Z₀) ≤ e^{-δ² Z₀/4}`.
* `tail_030`  : rate `1/100`; `0.306 ℓ ≤ ∑ miss` gives `P(count ≤ 0.30 ℓ) ≤ e^{-ℓ/10^6}`.
* `tail_001`  : rate `1/100`; `0.09 ℓ ≤ ∑ miss` gives `P(count ≤ 0.01 ℓ) ≤ e^{-ℓ/10^6}`.

At the redraw:
* `qs`, `Z`, `Xm`   : the coupon list, `Z = ∑_{i ∈ rootSet} miss qs i`, and `X_i = miss qs i`
                      on `rootSet`, `0` elsewhere (`sum_Xm : ∑ X_i = Z`).
* `expect_act`      : `E[f (act L t g)] = Coupon.run f qs rootSet` for every `f`.
* `mean_act`        : the conditional mean of `|act L t g|` is `Z`.
* `hit_mem_act`     : `P(i ∈ act L t g) = X_i` for every colour `i`.
* `marked_030`, `marked_001`, `marked_tail` : the three tails for `|act L t g|`.

Squared norm of the root output law:
* `sq_norm_split`   : abstract experiment.  If off a bad event the output vector is bounded by
                      `w/D`, then `∑ p_i² ≤ ∑ (E w_i)²/D² + 2 P(bad)`.
* `root_sq_norm`    : the root redraws uniformly from `act L t g` when `M ≤ |act L t g|` and
                      makes an arbitrary probability choice otherwise.  Then
                      `∑ p_i² ≤ ∑ X_i²/((1-δ)Z)² + 2 P(|act| < (1-δ)Z ∨ |act| < M)`.
* `cap_ratio`, `root_sq_norm_cap` : with `∑ X_i² ≤ (1+a) Z - b`, `0 < b`, the bound
                      `(1+a)²/(4 b (1-δ)²) + 2 P(bad)`.
* `root_sq_norm_tail`  : bad probability replaced by `e^{-δ² Z/4} + P(|act| < M)`.
* `root_sq_norm_paper` : with `M ≤ 0.01 ℓ` and `0.09 ℓ ≤ Z` also `P(|act| < M) ≤ e^{-ℓ/10^6}`.

The factor `2` is stronger than the `3` asked for (`(a+b)² ≤ a² + 2b` when `0 ≤ a, b`, `a+b ≤ 1`).
-/

noncomputable section
open scoped Classical
open Finset Real
open Rare44 (ind ind_pos ind_neg ind_nonneg Experiment)

namespace Marked44
open PaperB

/-! ### Coupon tails -/

section Tail
variable {C : Type*} [Fintype C]

/-- `r/(1+r) ≤ 1 - e^{-r}` for `0 ≤ r`. -/
lemma one_sub_exp_neg_ge {r : ℝ} (hr : 0 ≤ r) : r / (1 + r) ≤ 1 - exp (-r) := by
  have h1 : 1 + r ≤ exp r := by linarith [add_one_le_exp r]
  have h2 : exp (-r) * (1 + r) ≤ 1 := by
    calc exp (-r) * (1 + r) ≤ exp (-r) * exp r := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h3 : (1 - exp (-r)) * (1 + r) = 1 + r - exp (-r) * (1 + r) := by ring
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `r - r² ≤ 1 - e^{-r}` for `0 ≤ r`. -/
lemma one_sub_exp_neg_ge' {r : ℝ} (hr : 0 ≤ r) : r - r ^ 2 ≤ 1 - exp (-r) := by
  refine le_trans ?_ (one_sub_exp_neg_ge hr)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hr 3]

lemma miss_sum_nonneg (qs : List (Coupon.Draw C)) (S : Finset C) :
    0 ≤ ∑ i ∈ S, Coupon.miss qs i :=
  sum_nonneg fun i _ => (Coupon.bounds qs i).1

/-- **Relative lower tail**, rate `δ/2`: at most `(1-δ) Z₀` survivors with probability at most
`e^{-δ² Z₀/4}` whenever `0 ≤ Z₀ ≤ ∑ miss`. -/
theorem tail_frac (qs : List (Coupon.Draw C)) (S : Finset C) {δ Z₀ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hZ0 : 0 ≤ Z₀) (hZ : Z₀ ≤ ∑ i ∈ S, Coupon.miss qs i) :
    Coupon.run (Coupon.small ((1 - δ) * Z₀)) qs S ≤ exp (-(δ ^ 2 * Z₀ / 4)) := by
  refine (Coupon.lower_tail qs S _ (by positivity : (0 : ℝ) ≤ δ / 2)).trans (exp_le_exp.mpr ?_)
  have hc := one_sub_exp_neg_ge' (by positivity : (0 : ℝ) ≤ δ / 2)
  have hc0 : 0 ≤ δ / 2 - (δ / 2) ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hZ (hc0.trans hc)
  have h2 := mul_le_mul_of_nonneg_right hc hZ0
  nlinarith

/-- **`0.30 ℓ` tail**, rate `1/100`. -/
theorem tail_030 (qs : List (Coupon.Draw C)) (S : Finset C) {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hZ : 306 / 1000 * ℓ ≤ ∑ i ∈ S, Coupon.miss qs i) :
    Coupon.run (Coupon.small (30 / 100 * ℓ)) qs S ≤ exp (-ℓ / 10 ^ 6) := by
  refine (Coupon.lower_tail qs S _ (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans (exp_le_exp.mpr ?_)
  have hc : (1 : ℝ) / 101 ≤ 1 - exp (-(1 / 100)) :=
    le_trans (by norm_num) (one_sub_exp_neg_ge (by norm_num))
  have h1 := mul_le_mul_of_nonneg_right hc (miss_sum_nonneg qs S)
  nlinarith

/-- **`0.01 ℓ` tail**, rate `1/100`. -/
theorem tail_001 (qs : List (Coupon.Draw C)) (S : Finset C) {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hZ : 9 / 100 * ℓ ≤ ∑ i ∈ S, Coupon.miss qs i) :
    Coupon.run (Coupon.small (1 / 100 * ℓ)) qs S ≤ exp (-ℓ / 10 ^ 6) := by
  refine (Coupon.lower_tail qs S _ (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans (exp_le_exp.mpr ?_)
  have hc : (1 : ℝ) / 101 ≤ 1 - exp (-(1 / 100)) :=
    le_trans (by norm_num) (one_sub_exp_neg_ge (by norm_num))
  have h1 := mul_le_mul_of_nonneg_right hc (miss_sum_nonneg qs S)
  nlinarith

/-- Indicator of a colour along the run: `P(i survives) = miss qs i` for `i ∈ S`, else `0`. -/
lemma run_ind (i : C) (qs : List (Coupon.Draw C)) (S : Finset C) :
    Coupon.run (fun T => ind (i ∈ T)) qs S = if i ∈ S then Coupon.miss qs i else 0 := by
  induction qs generalizing S with
  | nil =>
    show ind (i ∈ S) = _
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ind_pos hi]
      simp [Coupon.miss]
    · rw [ite_eq_right hi, ind_neg hi]
  | cons q qs ih =>
    have hm : Coupon.miss (q :: qs) i = (1 - q.p i) * Coupon.miss qs i := rfl
    rw [hm]
    simp only [Coupon.run, ih]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      have h : ∀ j, q.p j * (if i ∈ S.erase j then Coupon.miss qs i else 0) =
          q.p j * Coupon.miss qs i - (if i = j then q.p j * Coupon.miss qs i else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp
        · simp [mem_erase, hij, hi]
      rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, ← sum_mul, q.total, sum_ite_eq,
        ite_eq_left (mem_univ i)]
      ring
    · rw [ite_eq_right hi]
      refine sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (fun h => hi (mem_of_mem_erase h)), mul_zero]

end Tail

/-! ### Experiments: events and the abstract squared norm bound -/

section Norm
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

lemma hit_mono (X : Experiment Ω) {E F : Ω → Prop} (h : ∀ t, E t → F t) (ω : Ω) :
    X.hit E ω ≤ X.hit F ω := by
  simp only [Rare44.Experiment.hit]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (X.nonneg ω t)
  by_cases hE : E t
  · rw [ind_pos hE, ind_pos (h t hE)]
  · rw [ind_neg hE]
    exact ind_nonneg _

lemma hit_or_le (X : Experiment Ω) (E F : Ω → Prop) (ω : Ω) :
    X.hit (fun t => E t ∨ F t) ω ≤ X.hit E ω + X.hit F ω := by
  simp only [Rare44.Experiment.hit]
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (X.nonneg ω t)
  by_cases hE : E t <;> by_cases hF : F t <;> norm_num [ind, hE, hF]

/-- **Abstract squared norm bound.**  `out t` is a probability vector for every `t`; off the bad
event it is bounded by `w t / D`.  Then the averaged vector `p_i = E out_i` satisfies
`∑ p_i² ≤ ∑ (E w_i)²/D² + 2 P(bad)`, whatever `out` is on the bad event. -/
theorem sq_norm_split (X : Experiment Ω) (ω : Ω) (out w : Ω → ι → ℝ)
    (hnn : ∀ t i, 0 ≤ out t i) (hsum : ∀ t, ∑ i, out t i = 1) (hw : ∀ t i, 0 ≤ w t i)
    (bad : Ω → Prop) {D : ℝ} (hD : 0 < D) (hgood : ∀ t, ¬ bad t → ∀ i, out t i ≤ w t i / D) :
    ∑ i, (∑ t, X.P ω t * out t i) ^ 2 ≤
      ∑ i, (∑ t, X.P ω t * w t i) ^ 2 / D ^ 2 + 2 * X.hit bad ω := by
  have key : ∀ i, (∑ t, X.P ω t * out t i) ^ 2 ≤
      (∑ t, X.P ω t * w t i) ^ 2 / D ^ 2 + 2 * ∑ t, X.P ω t * (ind (bad t) * out t i) := by
    intro i
    have hsplit : ∑ t, X.P ω t * out t i =
        ∑ t, X.P ω t * (ind (¬ bad t) * out t i) + ∑ t, X.P ω t * (ind (bad t) * out t i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : bad t
      · rw [ind_neg (not_not_intro h), ind_pos h]
        ring
      · rw [ind_pos h, ind_neg h]
        ring
    have hout1 : ∀ t, out t i ≤ 1 := fun t =>
      (single_le_sum (fun j _ => hnn t j) (mem_univ i)).trans_eq (hsum t)
    have ha0 : 0 ≤ ∑ t, X.P ω t * (ind (¬ bad t) * out t i) :=
      sum_nonneg fun t _ => mul_nonneg (X.nonneg ω t) (mul_nonneg (ind_nonneg _) (hnn t i))
    have hb0 : 0 ≤ ∑ t, X.P ω t * (ind (bad t) * out t i) :=
      sum_nonneg fun t _ => mul_nonneg (X.nonneg ω t) (mul_nonneg (ind_nonneg _) (hnn t i))
    have hp1 : ∑ t, X.P ω t * out t i ≤ 1 := by
      calc ∑ t, X.P ω t * out t i ≤ ∑ t, X.P ω t * 1 :=
            sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hout1 t) (X.nonneg ω t)
        _ = 1 := by simp only [mul_one]; exact X.stochastic ω
    have haY : ∑ t, X.P ω t * (ind (¬ bad t) * out t i) ≤ (∑ t, X.P ω t * w t i) / D := by
      rw [sum_div]
      refine sum_le_sum fun t _ => ?_
      by_cases h : bad t
      · rw [ind_neg (not_not_intro h), zero_mul, mul_zero]
        exact div_nonneg (mul_nonneg (X.nonneg ω t) (hw t i)) hD.le
      · rw [ind_pos h, one_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hgood t h i) (X.nonneg ω t)
    have hsq := pow_le_pow_left₀ ha0 haY 2
    rw [div_pow] at hsq
    rw [hsplit] at hp1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hp1 hb0]
  have htot : ∑ i, ∑ t, X.P ω t * (ind (bad t) * out t i) = X.hit bad ω := by
    simp only [Rare44.Experiment.hit]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp_rw [← mul_assoc]
    rw [← mul_sum, hsum, mul_one]
  calc ∑ i, (∑ t, X.P ω t * out t i) ^ 2
      ≤ ∑ i, ((∑ t, X.P ω t * w t i) ^ 2 / D ^ 2 +
          2 * ∑ t, X.P ω t * (ind (bad t) * out t i)) := sum_le_sum fun i _ => key i
    _ = ∑ i, (∑ t, X.P ω t * w t i) ^ 2 / D ^ 2 + 2 * X.hit bad ω := by
      rw [sum_add_distrib, ← mul_sum, htot]

/-- **Ratio given `eq:cap`.**  `S₂ ≤ (1+a) Z - b` gives `S₂/((1-δ)Z)² ≤ (1+a)²/(4 b (1-δ)²)`. -/
lemma cap_ratio {S₂ Z a b δ : ℝ} (hZ : 0 < Z) (hb : 0 < b) (hδ : δ < 1)
    (hcap : S₂ ≤ (1 + a) * Z - b) :
    S₂ / ((1 - δ) * Z) ^ 2 ≤ (1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) := by
  have h1δ : 0 < 1 - δ := by linarith
  have he : 0 < (1 - δ) ^ 2 := by positivity
  rw [div_le_div_iff₀ (pow_pos (mul_pos h1δ hZ) 2) (by positivity)]
  have h1 : 4 * b * ((1 + a) * Z - b) ≤ ((1 + a) * Z) ^ 2 := by
    nlinarith [sq_nonneg ((1 + a) * Z - 2 * b)]
  have h2 := mul_le_mul_of_nonneg_left hcap (by positivity : (0 : ℝ) ≤ 4 * b * (1 - δ) ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left h1 he.le]

end Norm

/-! ### The redraw at an independent set of neighbours of the root -/

section Redraw
open Independent44 Root44
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (m : ℕ)

/-- The coupon list of the redraw: uniform draws on the effective lists, in the order
`A.toList` (as in `Draw44.window_toList`). -/
def qs (A : Finset V) (s : LState G L) : List (Coupon.Draw C) :=
  A.toList.map fun y => Draw44.unif (eff L m s y) (Draw44.eff_nonempty L m s y)

/-- The conditional mean of the available list at the root. -/
def Z (A : Finset V) (s : LState G L) (g : V) : ℝ :=
  ∑ i ∈ rootSet L m A s g, Coupon.miss (qs L m A s) i

/-- The miss probabilities on `rootSet`, zero elsewhere. -/
def Xm (A : Finset V) (s : LState G L) (g : V) (i : C) : ℝ :=
  if i ∈ rootSet L m A s g then Coupon.miss (qs L m A s) i else 0

variable {A : Finset V}

lemma Z_nonneg (s : LState G L) (g : V) : 0 ≤ Z L m A s g :=
  miss_sum_nonneg _ _

lemma sum_Xm (s : LState G L) (g : V) : ∑ i, Xm L m A s g i = Z L m A s g := by
  unfold Xm Z
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- **Functions of the root list.**  `E[f (act L t g)] = Coupon.run f qs rootSet`. -/
theorem expect_act (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L)
    (f : Finset C → ℝ) :
    Draw44.expect (experiment L A m) (fun t => f (act L t g)) s =
      Coupon.run f (qs L m A s) (rootSet L m A s g) := by
  have h : Draw44.expect (experiment L A m) (fun t => f (act L t g)) s =
      Draw44.expect (experiment L A m) (fun t => f (rootSet L m A s g \ A.image t.1.val)) s := by
    unfold Draw44.expect
    refine sum_congr rfl fun t _ => ?_
    rcases ((experiment L A m).nonneg s t).lt_or_eq with hpos | hzero
    · dsimp only
      rw [rootSet_sdiff L m hA hAg s t hpos]
    · rw [← hzero, zero_mul, zero_mul]
  rw [h]
  exact Draw44.expect_run L m hA s A.toList A.nodup_toList A.toList_toFinset _ f

/-- **Conditional mean.**  `E |act L t g| = Z = ∑_{i ∈ rootSet} miss qs i`. -/
theorem mean_act (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) :
    Draw44.expect (experiment L A m) (fun t => ((act L t g).card : ℝ)) s = Z L m A s g :=
  (expect_act L m hA hAg s fun T => (T.card : ℝ)).trans (Coupon.mean _ _)

/-- **Colour probabilities.**  `P(i ∈ act L t g) = X_i`. -/
theorem hit_mem_act (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) (i : C) :
    (experiment L A m).hit (fun t => i ∈ act L t g) s = Xm L m A s g i :=
  (Draw44.hit_eq_expect _ _ _).trans
    ((expect_act L m hA hAg s fun T => ind (i ∈ T)).trans (run_ind i _ _))

/-- Short-root events as coupon runs. -/
theorem hit_act_run (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) (r : ℝ) :
    (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ r) s =
      Coupon.run (Coupon.small r) (qs L m A s) (rootSet L m A s g) := by
  rw [hit_act_eq L m hA hAg s r]
  exact Draw44.hit_small_run L m hA s A.toList A.nodup_toList A.toList_toFinset _ r

/-- **`0.30 ℓ` at the redraw** from `0.306 ℓ ≤ Z`. -/
theorem marked_030 (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) {ℓ : ℝ}
    (hl : 0 ≤ ℓ) (hZ : 306 / 1000 * ℓ ≤ Z L m A s g) :
    (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) s ≤
      exp (-ℓ / 10 ^ 6) := by
  rw [hit_act_run L m hA hAg s]
  exact tail_030 _ _ hl hZ

/-- **`0.01 ℓ` at the redraw** from `0.09 ℓ ≤ Z`. -/
theorem marked_001 (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) {ℓ : ℝ}
    (hl : 0 ≤ ℓ) (hZ : 9 / 100 * ℓ ≤ Z L m A s g) :
    (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ 1 / 100 * ℓ) s ≤
      exp (-ℓ / 10 ^ 6) := by
  rw [hit_act_run L m hA hAg s]
  exact tail_001 _ _ hl hZ

/-- **Relative tail at the redraw.**  `P(|act| ≤ (1-δ) Z) ≤ e^{-δ² Z/4}` for `0 ≤ δ ≤ 1`. -/
theorem marked_tail (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (experiment L A m).hit
        (fun t => ((act L t g).card : ℝ) ≤ (1 - δ) * Z L m A s g) s ≤
      exp (-(δ ^ 2 * Z L m A s g / 4)) := by
  rw [hit_act_run L m hA hAg s]
  exact tail_frac _ _ hδ0 hδ1 (Z_nonneg L m s g) le_rfl

/-! ### Squared norm of the output law at the root -/

/-- **Squared norm at the root.**  After the redraw at `A`, the root draws uniformly from its
actual list when that has at least `M` colours, and uses an arbitrary probability vector
otherwise.  With `p_i` the resulting probability of colour `i`,
`∑ p_i² ≤ ∑ X_i²/((1-δ)Z)² + 2 P(|act| < (1-δ) Z ∨ |act| < M)`. -/
theorem root_sq_norm (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) (M : ℕ)
    (out : LState G L → C → ℝ) (hnn : ∀ t i, 0 ≤ out t i) (hsum : ∀ t, ∑ i, out t i = 1)
    (hunif : ∀ t, M ≤ (act L t g).card → ∀ i,
      out t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    {δ : ℝ} (hδ : δ < 1) (hZ : 0 < Z L m A s g) :
    ∑ i, Draw44.expect (experiment L A m) (fun t => out t i) s ^ 2 ≤
      ∑ i, Xm L m A s g i ^ 2 / ((1 - δ) * Z L m A s g) ^ 2 +
        2 * (experiment L A m).hit (fun t => ((act L t g).card : ℝ) < (1 - δ) * Z L m A s g ∨
          (act L t g).card < M) s := by
  have hD : 0 < (1 - δ) * Z L m A s g := mul_pos (by linarith) hZ
  have key := sq_norm_split (experiment L A m) s out (fun t i => ind (i ∈ act L t g)) hnn hsum
    (fun t i => ind_nonneg _)
    (fun t => ((act L t g).card : ℝ) < (1 - δ) * Z L m A s g ∨ (act L t g).card < M) hD
    (fun t ht i => by
      obtain ⟨h1, h2⟩ := not_or.mp ht
      rw [hunif t (not_lt.mp h2) i]
      exact div_le_div_of_nonneg_left (ind_nonneg _) hD (not_lt.mp h1))
  have hY : ∀ i, ∑ t, (experiment L A m).P s t * ind (i ∈ act L t g) = Xm L m A s g i :=
    fun i => hit_mem_act L m hA hAg s i
  simp only [hY] at key
  exact key

/-- **Squared norm given `eq:cap`.**  With `∑ X_i² ≤ (1+a) Z - b` and `0 < b`,
`∑ p_i² ≤ (1+a)²/(4 b (1-δ)²) + 2 P(bad)`. -/
theorem root_sq_norm_cap (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) (M : ℕ)
    (out : LState G L → C → ℝ) (hnn : ∀ t i, 0 ≤ out t i) (hsum : ∀ t, ∑ i, out t i = 1)
    (hunif : ∀ t, M ≤ (act L t g).card → ∀ i,
      out t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    {δ a b : ℝ} (hδ : δ < 1) (hZ : 0 < Z L m A s g) (hb : 0 < b)
    (hcap : ∑ i, Xm L m A s g i ^ 2 ≤ (1 + a) * Z L m A s g - b) :
    ∑ i, Draw44.expect (experiment L A m) (fun t => out t i) s ^ 2 ≤
      (1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) +
        2 * (experiment L A m).hit (fun t => ((act L t g).card : ℝ) < (1 - δ) * Z L m A s g ∨
          (act L t g).card < M) s := by
  refine (root_sq_norm L m hA hAg s M out hnn hsum hunif hδ hZ).trans ?_
  rw [← sum_div]
  linarith [cap_ratio hZ hb hδ hcap]

/-- **Squared norm with the relative tail.**  The bad probability is at most
`e^{-δ² Z/4} + P(|act| < M)`. -/
theorem root_sq_norm_tail (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) (M : ℕ)
    (out : LState G L → C → ℝ) (hnn : ∀ t i, 0 ≤ out t i) (hsum : ∀ t, ∑ i, out t i = 1)
    (hunif : ∀ t, M ≤ (act L t g).card → ∀ i,
      out t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    {δ a b : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hZ : 0 < Z L m A s g) (hb : 0 < b)
    (hcap : ∑ i, Xm L m A s g i ^ 2 ≤ (1 + a) * Z L m A s g - b) :
    ∑ i, Draw44.expect (experiment L A m) (fun t => out t i) s ^ 2 ≤
      (1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) +
        2 * (exp (-(δ ^ 2 * Z L m A s g / 4)) +
          (experiment L A m).hit (fun t => (act L t g).card < M) s) := by
  refine (root_sq_norm_cap L m hA hAg s M out hnn hsum hunif hδ hZ hb hcap).trans ?_
  have h1 := hit_or_le (experiment L A m)
    (fun t => ((act L t g).card : ℝ) < (1 - δ) * Z L m A s g) (fun t => (act L t g).card < M) s
  have h2 := hit_mono (experiment L A m)
    (E := fun t => ((act L t g).card : ℝ) < (1 - δ) * Z L m A s g)
    (F := fun t => ((act L t g).card : ℝ) ≤ (1 - δ) * Z L m A s g) (fun t h => h.le) s
  have h3 := marked_tail L m hA hAg s hδ0 hδ.le
  linarith

/-- **Paper instance.**  Root threshold `M ≤ 0.01 ℓ` and `0.09 ℓ ≤ Z`:
`∑ p_i² ≤ (1+a)²/(4 b (1-δ)²) + 2 (e^{-δ² Z/4} + e^{-ℓ/10^6})`. -/
theorem root_sq_norm_paper (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L)
    (M : ℕ) (out : LState G L → C → ℝ) (hnn : ∀ t i, 0 ≤ out t i)
    (hsum : ∀ t, ∑ i, out t i = 1)
    (hunif : ∀ t, M ≤ (act L t g).card → ∀ i,
      out t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    {δ a b ℓ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hl : 0 ≤ ℓ) (hM : (M : ℝ) ≤ 1 / 100 * ℓ)
    (hZℓ : 9 / 100 * ℓ ≤ Z L m A s g) (hZ : 0 < Z L m A s g) (hb : 0 < b)
    (hcap : ∑ i, Xm L m A s g i ^ 2 ≤ (1 + a) * Z L m A s g - b) :
    ∑ i, Draw44.expect (experiment L A m) (fun t => out t i) s ^ 2 ≤
      (1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) +
        2 * (exp (-(δ ^ 2 * Z L m A s g / 4)) + exp (-ℓ / 10 ^ 6)) := by
  refine (root_sq_norm_tail L m hA hAg s M out hnn hsum hunif hδ0 hδ hZ hb hcap).trans ?_
  have h1 := hit_mono (experiment L A m)
    (E := fun t => (act L t g).card < M)
    (F := fun t => ((act L t g).card : ℝ) ≤ 1 / 100 * ℓ)
    (fun t h => by
      have : ((act L t g).card : ℝ) < M := by exact_mod_cast h
      linarith) s
  have h2 := marked_001 L m hA hAg s hl hZℓ
  linarith

end Redraw

end Marked44

#print axioms Marked44.one_sub_exp_neg_ge
#print axioms Marked44.one_sub_exp_neg_ge'
#print axioms Marked44.tail_frac
#print axioms Marked44.tail_030
#print axioms Marked44.tail_001
#print axioms Marked44.run_ind
#print axioms Marked44.hit_mono
#print axioms Marked44.hit_or_le
#print axioms Marked44.sq_norm_split
#print axioms Marked44.cap_ratio
#print axioms Marked44.sum_Xm
#print axioms Marked44.expect_act
#print axioms Marked44.mean_act
#print axioms Marked44.hit_mem_act
#print axioms Marked44.hit_act_run
#print axioms Marked44.marked_030
#print axioms Marked44.marked_001
#print axioms Marked44.marked_tail
#print axioms Marked44.root_sq_norm
#print axioms Marked44.root_sq_norm_cap
#print axioms Marked44.root_sq_norm_tail
#print axioms Marked44.root_sq_norm_paper
