module
public import Bounded44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Compose44: `eq:cap` through the preliminary product and the root redraw (`Sweep.tex`, end)

Integrates `Bounded44.cap_window_tail` (the cap bound on the preliminary product, simultaneous
over deletions) with the marked-site test of `Marked44` at the root.

Preliminary experiment.  Independent children `j` with outcome laws `μ j` (product weights
`prodP μ`), and the outcomes `θ ∈ Θ` of everything else (other neighbours, fixed bans) with an
arbitrary conditional law `ν ω θ` given the children.  Joint weights `jointP μ ν (ω, θ)`.
For each preliminary outcome `w` the root redraw starts from a state `s w`, with deterministic
translation `Xm (s w) i = if i ∈ T w then Xp h w.1 i else 0`: the miss probabilities of the redraw
are the product variables `X_i = ∏_j (1 - h_{ji})` of `Clipped44`, masked by the retained labels
`T w`, the index space being all colours (`S = univ`).  The number of deleted labels
`|univ \ T w|` is at most `k` except on an event of probability at most `p`.

Abstract averaging:
* `jensen_sq`, `avg_sq_le` : `∑_i (E v_i)² ≤ E ∑_i v_i²` for probability weights.
* `avg_split`              : `f ≤ Q` off a bad event and `f ≤ 1` everywhere give
                             `E f ≤ Q + P(bad)`.

The window (`CapHyp`: the hypotheses of `cap_window_tail` with `S = univ`):
* `capLow`, `capBad`       : `b = q e^{-R} (1 - exp(2ρ(1+R))/B) - e - k a` and the tail event.
* `CapHyp.tail`            : `P(capBad) ≤ exp(-e²/(8 N a²))`.
* `Bad`, `bad_prob`        : `Bad w` is `k < |univ \ T w|` or `capBad w.1`;
                             `P(Bad) ≤ exp(-e²/(8 N a²)) + p` under the joint weights.
* `good_cap`               : off `Bad`, `Cap (X) (T w) a b` for every `b ≤ capLow`.

At the root (uniform redraw at an independent `A ⊆ G.nb g`):
* `Z_mask`, `sq_mask`      : `Z = ∑_{T} X_i`, `∑ Xm_i² = ∑_{T} X_i²`.
* `good_sq`                : on one good outcome, `root_sq_norm_paper` with `Z ≥ b`.
* `avg_030`                : (1) `b ≥ 0.306 ℓ` gives averaged `P(|act| ≤ 0.30 ℓ) ≤ e^{-ℓ/10^6} + P_bad`.
* `avg_001`, `avg_short`   : `b ≥ 0.09 ℓ` gives averaged `P(|act| ≤ 0.01 ℓ)` and `P(|act| < M)`
                             (`M ≤ 0.01 ℓ`) at most `e^{-ℓ/10^6} + P_bad`.
* `avg_sq_norm`            : (2) with `b ≥ 0.09 ℓ`, `M ≤ 0.01 ℓ`, `0 ≤ δ < 1`, the averaged output
                             vector `p_i` of the uniform rule satisfies
                             `∑ p_i² ≤ (1+a)²/(4 b (1-δ)²) + 2 (e^{-δ² b/4} + e^{-ℓ/10^6}) + P_bad`,
                             with `P_bad = exp(-e²/(8 N a²)) + p`.
-/

noncomputable section
open scoped Classical
open Finset Real
open Rare44 (ind ind_pos ind_neg ind_nonneg Experiment)

namespace Compose44
open Clipped44 Bounded44

/-! ### Abstract averaging -/

section Avg
variable {W : Type*} [Fintype W] {wt : W → ℝ}

/-- **Jensen for the square.**  `(E f)² ≤ E f²` for probability weights. -/
lemma jensen_sq (hwt0 : ∀ w, 0 ≤ wt w) (hwt1 : ∑ w, wt w = 1) (f : W → ℝ) :
    (∑ w, wt w * f w) ^ 2 ≤ ∑ w, wt w * f w ^ 2 := by
  set M := ∑ w, wt w * f w
  have h0 : 0 ≤ ∑ w, wt w * (f w - M) ^ 2 :=
    sum_nonneg fun w _ => mul_nonneg (hwt0 w) (sq_nonneg _)
  have e : ∑ w, wt w * (f w - M) ^ 2 = ∑ w, wt w * f w ^ 2 - M ^ 2 := by
    calc ∑ w, wt w * (f w - M) ^ 2 = ∑ w, (wt w * f w ^ 2 - 2 * M * (wt w * f w) + M ^ 2 * wt w) :=
          sum_congr rfl fun w _ => by ring
      _ = ∑ w, wt w * f w ^ 2 - 2 * M * M + M ^ 2 * ∑ w, wt w := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      _ = _ := by rw [hwt1]; ring
  linarith

/-- **Jensen for the squared norm of an averaged vector.** -/
theorem avg_sq_le {ι : Type*} [Fintype ι] (hwt0 : ∀ w, 0 ≤ wt w) (hwt1 : ∑ w, wt w = 1)
    (v : W → ι → ℝ) :
    ∑ i, (∑ w, wt w * v w i) ^ 2 ≤ ∑ w, wt w * ∑ i, v w i ^ 2 := by
  calc ∑ i, (∑ w, wt w * v w i) ^ 2 ≤ ∑ i, ∑ w, wt w * v w i ^ 2 :=
        sum_le_sum fun i _ => jensen_sq hwt0 hwt1 _
    _ = ∑ w, wt w * ∑ i, v w i ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun w _ => (mul_sum _ _ _).symm

/-- **Good/bad split.**  `f ≤ Q` off `bad`, `f ≤ 1` everywhere and `0 ≤ Q` give
`E f ≤ Q + P(bad)`. -/
theorem avg_split (hwt0 : ∀ w, 0 ≤ wt w) (hwt1 : ∑ w, wt w = 1) (f : W → ℝ) (bad : W → Prop)
    {Q : ℝ} (hQ : 0 ≤ Q) (hgood : ∀ w, ¬ bad w → f w ≤ Q) (hone : ∀ w, f w ≤ 1) :
    ∑ w, wt w * f w ≤ Q + ∑ w, wt w * ind (bad w) := by
  have hpt : ∀ w, f w ≤ Q + ind (bad w) := by
    intro w
    by_cases hb : bad w
    · rw [ind_pos hb]; linarith [hone w]
    · rw [ind_neg hb, add_zero]; exact hgood w hb
  calc ∑ w, wt w * f w ≤ ∑ w, wt w * (Q + ind (bad w)) :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hwt0 w)
    _ = Q + ∑ w, wt w * ind (bad w) := by
        simp only [mul_add]
        rw [sum_add_distrib, ← sum_mul, hwt1, one_mul]

lemma ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> norm_num [ind, hP, hQ]

lemma sum_filter_ind (f : W → ℝ) (E : W → Prop) :
    ∑ w ∈ univ.filter E, f w = ∑ w, f w * ind (E w) := by
  rw [sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases hE : E w
  · rw [ite_eq_left hE, ind_pos hE, mul_one]
  · rw [ite_eq_right hE, ind_neg hE, mul_zero]

end Avg

/-! ### The preliminary product with the other neighbours -/

section Joint
variable {J : Type*} [Fintype J] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)] {Θ : Type*} [Fintype Θ]

/-- Joint weights: children `prodP μ`, then the other neighbours with conditional law `ν ω`. -/
def jointP (μ : ∀ j, Ωc j → ℝ) (ν : (∀ j, Ωc j) → Θ → ℝ) (w : (∀ j, Ωc j) × Θ) : ℝ :=
  prodP μ w.1 * ν w.1 w.2

variable {μ : ∀ j, Ωc j → ℝ} {ν : (∀ j, Ωc j) → Θ → ℝ}

lemma jointP_nonneg (hμ0 : ∀ j x, 0 ≤ μ j x) (hν0 : ∀ ω θ, 0 ≤ ν ω θ) (w : (∀ j, Ωc j) × Θ) :
    0 ≤ jointP μ ν w :=
  mul_nonneg (prodP_nonneg μ hμ0 _) (hν0 _ _)

/-- Functions of the children only are averaged against `prodP μ`. -/
lemma jointP_marginal (hν1 : ∀ ω, ∑ θ, ν ω θ = 1) (F : (∀ j, Ωc j) → ℝ) :
    ∑ w, jointP μ ν w * F w.1 = ∑ ω, prodP μ ω * F ω := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  simp only [jointP]
  calc ∑ θ, prodP μ ω * ν ω θ * F ω = prodP μ ω * F ω * ∑ θ, ν ω θ := by
        rw [mul_sum]; exact sum_congr rfl fun θ _ => by ring
    _ = prodP μ ω * F ω := by rw [hν1, mul_one]

lemma sum_jointP (hμ1 : ∀ j, ∑ x, μ j x = 1) (hν1 : ∀ ω, ∑ θ, ν ω θ = 1) :
    ∑ w, jointP μ ν w = 1 := by
  have h := jointP_marginal (μ := μ) hν1 (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_prodP μ hμ1]

end Joint

/-! ### The window: hypotheses of `cap_window_tail` with `S = univ` -/

section Window
variable {J ι : Type*} [Fintype J] [Fintype ι] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)]

/-- The cap lower bound `b = q e^{-R} (1 - exp(2ρ(1+R))/B) - e - k a`. -/
def capLow (q R ρ B e a : ℝ) (k : ℕ) : ℝ :=
  q * exp (-R) * (1 - exp (2 * ρ * (1 + R)) / B) - e - k * a

/-- The hypotheses of `Bounded44.cap_window_tail` for the index set of all labels. -/
structure CapHyp (μ : ∀ j, Ωc j → ℝ) (h : ∀ j, Ωc j → ι → ℝ) (ρ d s₂ R B a e N : ℝ) : Prop where
  hμ0 : ∀ j x, 0 ≤ μ j x
  hμ1 : ∀ j, ∑ x, μ j x = 1
  hρ0 : 0 ≤ ρ
  hρ : ρ ≤ 1 / 4
  hh0 : ∀ j x i, 0 ≤ h j x i
  hhρ : ∀ j x i, h j x i ≤ ρ
  hmass : ∀ j x, ∑ i, h j x i ≤ 1
  hd : ∑ i, ∑ j, pm μ h j i ≤ d
  hs₂ : ∑ i, ∑ j, pm μ h j i ^ 2 ≤ s₂
  hR : d + s₂ / (2 * (1 - ρ)) ≤ Fintype.card ι * R
  hR0 : 0 ≤ 1 + R
  hB : exp (2 * ρ * (1 + R)) ≤ B
  ha : B * (exp (-R) * (1 + R)) ≤ a
  ha0 : 0 < a
  he : 0 ≤ e
  hN : (Fintype.card J : ℝ) ≤ N
  hN0 : 0 < N

/-- Some deletion of at most `k` labels violates `Cap` with the bound `b₀`. -/
def capBad (h : ∀ j, Ωc j → ι → ℝ) (a b₀ : ℝ) (k : ℕ) (ω : ∀ j, Ωc j) : Prop :=
  ∃ T ⊆ (univ : Finset ι), (univ \ T).card ≤ k ∧ ¬ Cap (Xp h ω) T a b₀

variable {μ : ∀ j, Ωc j → ℝ} {h : ∀ j, Ωc j → ι → ℝ} {ρ d s₂ R B a e N : ℝ}

/-- **The cap tail**, from `Bounded44.cap_window_tail`. -/
theorem CapHyp.tail (H : CapHyp μ h ρ d s₂ R B a e N) (k : ℕ) :
    ∑ ω, prodP μ ω * ind (capBad h a (capLow (Fintype.card ι) R ρ B e a k) k ω) ≤
      exp (-(e ^ 2 / (8 * N * a ^ 2))) := by
  have hR : d + s₂ / (2 * (1 - ρ)) ≤ (univ : Finset ι).card * R := by
    rw [card_univ]; exact H.hR
  have t := cap_window_tail H.hμ0 H.hμ1 H.hρ0 H.hρ H.hh0 H.hhρ univ H.hmass k H.hd H.hs₂ hR
    H.hR0 H.hB H.ha H.ha0 H.he H.hN H.hN0
  rw [← sum_filter_ind]
  convert t using 2
  ext ω
  rw [mem_filter, mem_filter]
  simp only [capBad, capLow, card_univ]

lemma cap_mono {X : ι → ℝ} {T : Finset ι} {a b b' : ℝ} (hc : Cap X T a b') (hb : b ≤ b') :
    Cap X T a b :=
  ⟨hb.trans hc.1, by linarith [hc.2]⟩

end Window

/-! ### Bad outcomes of the preliminary experiment -/

section Bad
variable {J ι : Type*} [Fintype J] [Fintype ι] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)]
  {Θ : Type*} [Fintype Θ]

/-- Bad preliminary outcome: more than `k` deletions, or the cap fails for some deletion of at
most `k` labels. -/
def Bad (h : ∀ j, Ωc j → ι → ℝ) (T : (∀ j, Ωc j) × Θ → Finset ι) (a b₀ : ℝ) (k : ℕ)
    (w : (∀ j, Ωc j) × Θ) : Prop :=
  k < (univ \ T w).card ∨ capBad h a b₀ k w.1

variable {μ : ∀ j, Ωc j → ℝ} {h : ∀ j, Ωc j → ι → ℝ} {ρ d s₂ R B a e N : ℝ}
  {ν : (∀ j, Ωc j) → Θ → ℝ} {T : (∀ j, Ωc j) × Θ → Finset ι} {k : ℕ} {p : ℝ}

/-- **Probability of a bad preliminary outcome.** -/
theorem bad_prob (H : CapHyp μ h ρ d s₂ R B a e N) (hν0 : ∀ ω θ, 0 ≤ ν ω θ)
    (hν1 : ∀ ω, ∑ θ, ν ω θ = 1)
    (hdel : ∑ w, jointP μ ν w * ind (k < (univ \ T w).card) ≤ p) :
    ∑ w, jointP μ ν w * ind (Bad h T a (capLow (Fintype.card ι) R ρ B e a k) k w) ≤
      exp (-(e ^ 2 / (8 * N * a ^ 2))) + p := by
  set b₀ := capLow (Fintype.card ι) R ρ B e a k
  have h1 : ∑ w, jointP μ ν w * ind (Bad h T a b₀ k w) ≤
      ∑ w, jointP μ ν w * ind (k < (univ \ T w).card) +
        ∑ w, jointP μ ν w * ind (capBad h a b₀ k w.1) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ind_or_le _ _) (jointP_nonneg H.hμ0 hν0 w)
  have h2 := jointP_marginal (μ := μ) hν1 (fun ω => ind (capBad h a b₀ k ω))
  have h3 := H.tail k
  linarith

/-- **Good outcomes satisfy the cap** on their retained labels, for every `b ≤ capLow`. -/
lemma good_cap {b₀ b a : ℝ} (hb : b ≤ b₀) {w : (∀ j, Ωc j) × Θ} (hw : ¬ Bad h T a b₀ k w) :
    Cap (Xp h w.1) (T w) a b := by
  obtain ⟨hk, hc⟩ := not_or.mp hw
  refine cap_mono ?_ hb
  by_contra hn
  exact hc ⟨T w, subset_univ _, not_lt.mp hk, hn⟩

end Bad

/-! ### At the root -/

section Root
open PaperB Independent44 Root44 Marked44
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (m : ℕ)
  {A : Finset V}

lemma Z_mask {s : LState G L} {g : V} {T : Finset C} {X : C → ℝ}
    (hT : ∀ i, Xm L m A s g i = if i ∈ T then X i else 0) :
    Marked44.Z L m A s g = ∑ i ∈ T, X i := by
  rw [← sum_Xm, sum_congr rfl fun i _ => hT i, ← sum_filter, filter_mem_eq_inter, univ_inter]

lemma sq_mask {s : LState G L} {g : V} {T : Finset C} {X : C → ℝ}
    (hT : ∀ i, Xm L m A s g i = if i ∈ T then X i else 0) :
    ∑ i, Xm L m A s g i ^ 2 = ∑ i ∈ T, X i ^ 2 := by
  have e : ∀ i, Xm L m A s g i ^ 2 = if i ∈ T then X i ^ 2 else 0 := by
    intro i
    rw [hT i]
    split_ifs <;> ring
  rw [sum_congr rfl fun i _ => e i, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Under the mask, `Cap` with `0.09 ℓ ≤ b`, `0 < ℓ` gives `b ≤ Z`, `0 < Z` and the `hcap`
hypothesis of `Marked44.root_sq_norm_cap`. -/
lemma mask_cap {s : LState G L} {g : V} {T : Finset C} {X : C → ℝ}
    (hT : ∀ i, Xm L m A s g i = if i ∈ T then X i else 0) {a b : ℝ} (hc : Cap X T a b) :
    b ≤ Marked44.Z L m A s g ∧
      ∑ i, Xm L m A s g i ^ 2 ≤ (1 + a) * Marked44.Z L m A s g - b := by
  rw [Z_mask L m hT, sq_mask L m hT]
  exact hc

variable {L m}

lemma expect_sum_one (X : Experiment (LState G L)) (out : LState G L → C → ℝ)
    (hsum : ∀ t, ∑ i, out t i = 1) (s : LState G L) :
    ∑ i, Draw44.expect X (fun t => out t i) s = 1 := by
  unfold Draw44.expect
  rw [sum_comm]
  simp_rw [← mul_sum, hsum, mul_one]
  exact X.stochastic s

/-- A probability vector has squared norm at most one. -/
lemma expect_sq_le_one (X : Experiment (LState G L)) (out : LState G L → C → ℝ)
    (hnn : ∀ t i, 0 ≤ out t i) (hsum : ∀ t, ∑ i, out t i = 1) (s : LState G L) :
    ∑ i, Draw44.expect X (fun t => out t i) s ^ 2 ≤ 1 := by
  have h0 : ∀ i, 0 ≤ Draw44.expect X (fun t => out t i) s := fun i =>
    sum_nonneg fun t _ => mul_nonneg (X.nonneg s t) (hnn t i)
  have h1 := expect_sum_one X out hsum s
  have hle : ∀ i, Draw44.expect X (fun t => out t i) s ≤ 1 := fun i =>
    (single_le_sum (fun j _ => h0 j) (mem_univ i)).trans_eq h1
  calc ∑ i, Draw44.expect X (fun t => out t i) s ^ 2
      ≤ ∑ i, Draw44.expect X (fun t => out t i) s := sum_le_sum fun i _ => by
        have := h0 i; have := hle i; nlinarith
    _ = 1 := h1

lemma hit_le_one (X : Experiment (LState G L)) (E : LState G L → Prop) (s : LState G L) :
    X.hit E s ≤ 1 := by
  unfold Experiment.hit
  calc ∑ t, X.P s t * ind (E t) ≤ ∑ t, X.P s t * 1 := sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (by unfold ind; split_ifs <;> norm_num) (X.nonneg s t)
    _ = 1 := by simp only [mul_one]; exact X.stochastic s

/-- **One good outcome: squared norm at the root** (`root_sq_norm_paper` with `Z ≥ b`). -/
theorem good_sq (hA : Indep G A) {g : V} (hAg : A ⊆ G.nb g) (s : LState G L) (M : ℕ)
    (out : LState G L → C → ℝ) (hnn : ∀ t i, 0 ≤ out t i) (hsum : ∀ t, ∑ i, out t i = 1)
    (hunif : ∀ t, M ≤ (act L t g).card → ∀ i,
      out t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    {T : Finset C} {X : C → ℝ} (hT : ∀ i, Xm L m A s g i = if i ∈ T then X i else 0)
    {δ a b ℓ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hl : 0 < ℓ) (hM : (M : ℝ) ≤ 1 / 100 * ℓ)
    (hbℓ : 9 / 100 * ℓ ≤ b) (hc : Cap X T a b) :
    ∑ i, Draw44.expect (experiment L A m) (fun t => out t i) s ^ 2 ≤
      (1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) + 2 * (exp (-(δ ^ 2 * b / 4)) + exp (-ℓ / 10 ^ 6)) := by
  obtain ⟨hbZ, hcap⟩ := mask_cap L m hT hc
  have hb : 0 < b := by linarith
  have hZ : 0 < Marked44.Z L m A s g := hb.trans_le hbZ
  refine (root_sq_norm_paper L m hA hAg s M out hnn hsum hunif hδ0 hδ hl.le hM
    (by linarith) hZ hb hcap).trans ?_
  have : exp (-(δ ^ 2 * Marked44.Z L m A s g / 4)) ≤ exp (-(δ ^ 2 * b / 4)) :=
    exp_le_exp.mpr (by nlinarith [sq_nonneg δ])
  linarith

end Root

/-! ### The integrated statements -/

section Main
open PaperB Independent44 Root44 Marked44
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C} {m : ℕ}
  {A : Finset V} {g : V}
  {J : Type*} [Fintype J] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)] {Θ : Type*} [Fintype Θ]
  {μ : ∀ j, Ωc j → ℝ} {h : ∀ j, Ωc j → C → ℝ} {ρ d s₂ R B a e N : ℝ}
  {ν : (∀ j, Ωc j) → Θ → ℝ} {s : (∀ j, Ωc j) × Θ → LState G L}
  {T : (∀ j, Ωc j) × Θ → Finset C} {k : ℕ} {p b ℓ : ℝ}

/-- Generic composition: a per-outcome bound `Q` on good outcomes and `1` everywhere give the
averaged bound `Q + exp(-e²/(8 N a²)) + p`. -/
theorem compose (H : CapHyp μ h ρ d s₂ R B a e N) (hν0 : ∀ ω θ, 0 ≤ ν ω θ)
    (hν1 : ∀ ω, ∑ θ, ν ω θ = 1)
    (hdel : ∑ w, jointP μ ν w * ind (k < (univ \ T w).card) ≤ p)
    (f : (∀ j, Ωc j) × Θ → ℝ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hgood : ∀ w, ¬ Bad h T a (capLow (Fintype.card C) R ρ B e a k) k w → f w ≤ Q)
    (hone : ∀ w, f w ≤ 1) :
    ∑ w, jointP μ ν w * f w ≤ Q + (exp (-(e ^ 2 / (8 * N * a ^ 2))) + p) := by
  have h1 := avg_split (jointP_nonneg H.hμ0 hν0) (sum_jointP H.hμ1 hν1) f _ hQ hgood hone
  have h2 := bad_prob (T := T) H hν0 hν1 hdel
  linarith

variable (hA : Indep G A) (hAg : A ⊆ G.nb g) (H : CapHyp μ h ρ d s₂ R B a e N)
  (hν0 : ∀ ω θ, 0 ≤ ν ω θ) (hν1 : ∀ ω, ∑ θ, ν ω θ = 1)
  (hT : ∀ w i, Xm L m A (s w) g i = if i ∈ T w then Xp h w.1 i else 0)
  (hdel : ∑ w, jointP μ ν w * ind (k < (univ \ T w).card) ≤ p)
  (hbcap : b ≤ capLow (Fintype.card C) R ρ B e a k)
include hA hAg H hν0 hν1 hT hdel hbcap

/-- **(1) Terminal case.**  With `0.306 ℓ ≤ b`, the averaged probability that the actual redraw
leaves at most `0.30 ℓ` choices at the root is at most `e^{-ℓ/10^6} + exp(-e²/(8 N a²)) + p`. -/
theorem avg_030 (hl : 0 ≤ ℓ) (hbℓ : 306 / 1000 * ℓ ≤ b) :
    ∑ w, jointP μ ν w *
        (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) (s w) ≤
      exp (-ℓ / 10 ^ 6) + (exp (-(e ^ 2 / (8 * N * a ^ 2))) + p) := by
  refine compose H hν0 hν1 hdel _ (exp_pos _).le (fun w hw => ?_) (fun w => hit_le_one _ _ _)
  have hbZ := (mask_cap L m (hT w) (good_cap hbcap hw)).1
  exact marked_030 L m hA hAg (s w) hl (by linarith)

/-- **At most `0.01 ℓ` choices.**  With `0.09 ℓ ≤ b`. -/
theorem avg_001 (hl : 0 ≤ ℓ) (hbℓ : 9 / 100 * ℓ ≤ b) :
    ∑ w, jointP μ ν w *
        (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ 1 / 100 * ℓ) (s w) ≤
      exp (-ℓ / 10 ^ 6) + (exp (-(e ^ 2 / (8 * N * a ^ 2))) + p) := by
  refine compose H hν0 hν1 hdel _ (exp_pos _).le (fun w hw => ?_) (fun w => hit_le_one _ _ _)
  have hbZ := (mask_cap L m (hT w) (good_cap hbcap hw)).1
  exact marked_001 L m hA hAg (s w) hl (by linarith)

/-- **Fewer than `M` choices** (the skip of the uniform rule), `M ≤ 0.01 ℓ`, `0.09 ℓ ≤ b`. -/
theorem avg_short (hl : 0 ≤ ℓ) (hbℓ : 9 / 100 * ℓ ≤ b) (M : ℕ) (hM : (M : ℝ) ≤ 1 / 100 * ℓ) :
    ∑ w, jointP μ ν w * (experiment L A m).hit (fun t => (act L t g).card < M) (s w) ≤
      exp (-ℓ / 10 ^ 6) + (exp (-(e ^ 2 / (8 * N * a ^ 2))) + p) := by
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hit_mono (experiment L A m)
    (E := fun t => (act L t g).card < M)
    (F := fun t => ((act L t g).card : ℝ) ≤ 1 / 100 * ℓ) (fun t ht => ?_) (s w))
    (jointP_nonneg H.hμ0 hν0 w)).trans (avg_001 hA hAg H hν0 hν1 hT hdel hbcap hl hbℓ)
  have : ((act L t g).card : ℝ) < M := by exact_mod_cast ht
  linarith

/-- **(2) Squared norm of the averaged output vector.**  The root redraws uniformly from its
actual list when it has at least `M` colours and uses an arbitrary probability vector otherwise
(which may also depend on the preliminary outcome).  With `0.09 ℓ ≤ b`, `0 < ℓ`, `M ≤ 0.01 ℓ` and
`0 ≤ δ < 1`, the averaged output law `p_i = E_w E[out_w(t)_i | s w]` satisfies
`∑ p_i² ≤ (1+a)²/(4 b (1-δ)²) + 2 (e^{-δ² b/4} + e^{-ℓ/10^6}) + exp(-e²/(8 N a²)) + p`. -/
theorem avg_sq_norm (M : ℕ) (out : (∀ j, Ωc j) × Θ → LState G L → C → ℝ)
    (hnn : ∀ w t i, 0 ≤ out w t i) (hsum : ∀ w t, ∑ i, out w t i = 1)
    (hunif : ∀ w t, M ≤ (act L t g).card → ∀ i,
      out w t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hl : 0 < ℓ) (hM : (M : ℝ) ≤ 1 / 100 * ℓ)
    (hbℓ : 9 / 100 * ℓ ≤ b) :
    ∑ i, (∑ w, jointP μ ν w *
        Draw44.expect (experiment L A m) (fun t => out w t i) (s w)) ^ 2 ≤
      (1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) + 2 * (exp (-(δ ^ 2 * b / 4)) + exp (-ℓ / 10 ^ 6)) +
        (exp (-(e ^ 2 / (8 * N * a ^ 2))) + p) := by
  have hb : 0 < b := by linarith
  have hδ1 : 0 < 1 - δ := by linarith
  have hQ : 0 ≤ (1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) +
      2 * (exp (-(δ ^ 2 * b / 4)) + exp (-ℓ / 10 ^ 6)) := by positivity
  refine (avg_sq_le (jointP_nonneg H.hμ0 hν0) (sum_jointP H.hμ1 hν1) _).trans ?_
  refine compose H hν0 hν1 hdel _ hQ (fun w hw => ?_)
    (fun w => expect_sq_le_one _ (out w) (hnn w) (hsum w) (s w))
  exact good_sq hA hAg (s w) M (out w) (hnn w) (hsum w) (hunif w) (hT w) hδ0 hδ hl hM hbℓ
    (good_cap hbcap hw)

end Main

end Compose44

#print axioms Compose44.jensen_sq
#print axioms Compose44.avg_sq_le
#print axioms Compose44.avg_split
#print axioms Compose44.jointP_marginal
#print axioms Compose44.sum_jointP
#print axioms Compose44.CapHyp.tail
#print axioms Compose44.bad_prob
#print axioms Compose44.good_cap
#print axioms Compose44.Z_mask
#print axioms Compose44.sq_mask
#print axioms Compose44.mask_cap
#print axioms Compose44.expect_sq_le_one
#print axioms Compose44.hit_le_one
#print axioms Compose44.good_sq
#print axioms Compose44.compose
#print axioms Compose44.avg_030
#print axioms Compose44.avg_001
#print axioms Compose44.avg_short
#print axioms Compose44.avg_sq_norm
