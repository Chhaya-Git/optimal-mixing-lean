module
public import Marked44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Clipped44: the coupon calculation inside the window (`Sweep.tex`, proof of `eq:cap`)

Finite formalisation of the deterministic and mean part of `eq:cap`, i.e. everything in the
proof except the bounded differences tail and the binomial skip count.  Those enter only through
the size `e` of the allowed downward deviation of the truncated sum and the number `k` of deleted
labels.

Tangent trick (`L_i = e^{-R} (1 + R - t_i)_+`):
* `tang_le_exp`  : `L_i ≤ e^{-t_i} = W_i`.
* `tang_sum`     : `∑ t_i ≤ q R` gives `q e^{-R} ≤ ∑ L_i`.
* `lt_of_tang_pos` : `0 < L_i` forces `t_i < 1 + R`.
* `tang_le`      : `0 ≤ t_i` gives `L_i ≤ e^{-R} (1 + R)`.

Moment truncation (finite weights `P`, `mean P f = ∑ P ω f ω`):
* `min_ge_sub_sq` : `s - s²/b ≤ min s b`.
* `trunc_mean`    : `W ≤ E X`, `E X² ≤ C W²` (needed only if `0 < L`), `0 ≤ L ≤ W`, `B L ≤ a`
                    give `L (1 - C/B) ≤ E min(X, a)`.

Deletions on one outcome (`Cap X T a b` is `b ≤ ∑_T X ∧ ∑_T X² ≤ (1+a) ∑_T X - b`, the shape of
the hypothesis `hcap` of `Marked44.root_sq_norm_cap`):
* `sq_add_min_le` : `x² + min(x,a) ≤ (1+a) x` on `[0,1]`.
* `delete_bound`  : `Λ ≤ ∑_S min(X_i,a)` gives `Cap X T a (Λ - k a)` for every `T ⊆ S` with
                    `|S \ T| ≤ k`.
* `cap_abstract`, `cap_abstract_prob` : abstract finite statement, simultaneous over deletions,
  with bound `b = q e^{-R} (1 - C/B) - e - k a`.

Log sum and independence:
* `neg_log_le`   : `-log(1-p) ≤ p + p²/(2(1-ρ))` for `0 ≤ p ≤ ρ < 1`.
* `sum_tlog_le`  : `∑_{i ∈ S} t_i ≤ ∑ p + ∑ p²/(2(1-ρ))` for `t_i = -∑_j log(1 - p_{ji})`.
* `mean_prod`    : product weights, `E ∏_j f_j = ∏_j E f_j`.
* `mean_Xp`, `mean_Xp_sq_le` : for `X_i = ∏_j (1 - h_{ji})` with independent children,
  `E X_i = e^{-t_i}` and `E X_i² ≤ e^{-2 t_i} exp(2ρ ∑_j p_{ji})` when `0 ≤ h ≤ ρ ≤ 1/4`.

Integrated statement:
* `cap_window`, `cap_window_prob` : with `∑_{i,j} p ≤ d`, `∑ p² ≤ s₂`, `d + s₂/(2(1-ρ)) ≤ q R`,
  `exp(2ρ(1+R)) ≤ B`, `B e^{-R} (1+R) ≤ a`, every outcome whose truncated sum is at least its
  mean minus `e` satisfies `Cap X T a (q e^{-R} (1 - exp(2ρ(1+R))/B) - e - k a)` for every
  deletion of at most `k` labels.
* `paper_R` : the paper's `R = (d/q)(1 + v/(2ℓ(1-A/ℓ)))` with `s₂ = v d/ℓ`, `ρ = A/ℓ` meets
  `d + s₂/(2(1-ρ)) = q R`.
-/

noncomputable section
open scoped Classical
open Finset Real

namespace Clipped44

/-! ### Tangent trick -/

section Tangent

/-- The tangent minorant `L = e^{-R} (1 + R - t)_+` of `e^{-t}` at `t = R`. -/
def tang (R t : ℝ) : ℝ := exp (-R) * max (1 + R - t) 0

lemma tang_nonneg (R t : ℝ) : 0 ≤ tang R t :=
  mul_nonneg (exp_pos _).le (le_max_right _ _)

/-- `L ≤ W = e^{-t}`. -/
lemma tang_le_exp (R t : ℝ) : tang R t ≤ exp (-t) := by
  unfold tang
  rcases le_total (1 + R - t) 0 with h | h
  · rw [max_eq_right h, mul_zero]
    exact (exp_pos _).le
  · rw [max_eq_left h]
    have h1 : R - t + 1 ≤ exp (R - t) := add_one_le_exp _
    have h2 : exp (-t) = exp (-R) * exp (R - t) := by rw [← exp_add]; ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

lemma tang_ge (R t : ℝ) : exp (-R) * (1 + R - t) ≤ tang R t :=
  mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le

/-- **Tangent sum.**  `∑_{i ∈ S} t_i ≤ |S| R` gives `|S| e^{-R} ≤ ∑_{i ∈ S} L_i`. -/
theorem tang_sum {ι : Type*} (S : Finset ι) (t : ι → ℝ) {R : ℝ}
    (h : ∑ i ∈ S, t i ≤ S.card * R) : S.card * exp (-R) ≤ ∑ i ∈ S, tang R (t i) := by
  have he := exp_pos (-R)
  have h1 := mul_le_mul_of_nonneg_left h he.le
  calc (S.card : ℝ) * exp (-R) ≤ exp (-R) * (S.card * (1 + R) - ∑ i ∈ S, t i) := by nlinarith
    _ = ∑ i ∈ S, exp (-R) * (1 + R - t i) := by
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, tang R (t i) := sum_le_sum fun i _ => tang_ge R (t i)

lemma lt_of_tang_pos {R t : ℝ} (h : 0 < tang R t) : t < 1 + R := by
  by_contra hc
  have : max (1 + R - t) 0 = 0 := max_eq_right (by linarith)
  rw [tang, this, mul_zero] at h
  exact lt_irrefl _ h

lemma tang_le {R t : ℝ} (ht : 0 ≤ t) (hR : 0 ≤ 1 + R) : tang R t ≤ exp (-R) * (1 + R) :=
  mul_le_mul_of_nonneg_left (max_le (by linarith) hR) (exp_pos _).le

end Tangent

/-! ### Finite means and moment truncation -/

section Mean
variable {Ω : Type*} [Fintype Ω]

/-- Mean of `f` under finite weights `P`. -/
def mean (P : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, P ω * f ω

lemma mean_mono {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    mean P f ≤ mean P g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hP ω)

lemma mean_lin (P : Ω → ℝ) (f g : Ω → ℝ) (c₁ c₂ : ℝ) :
    mean P (fun ω => c₁ * f ω - c₂ * g ω) = c₁ * mean P f - c₂ * mean P g := by
  unfold mean
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by ring

lemma mean_sum {ι : Type*} (P : Ω → ℝ) (S : Finset ι) (f : Ω → ι → ℝ) :
    mean P (fun ω => ∑ i ∈ S, f ω i) = ∑ i ∈ S, mean P (fun ω => f ω i) := by
  unfold mean
  simp_rw [mul_sum]
  exact sum_comm

/-- `s - s²/b ≤ min s b` for `0 ≤ s`, `0 < b`. -/
lemma min_ge_sub_sq {s b : ℝ} (hs : 0 ≤ s) (hb : 0 < b) : s - s ^ 2 / b ≤ min s b := by
  rcases le_total s b with h | h
  · rw [min_eq_left h]
    have : 0 ≤ s ^ 2 / b := by positivity
    linarith
  · rw [min_eq_right h]
    have h2 : (s - b) * b ≤ s ^ 2 := by nlinarith [sq_nonneg (s - b)]
    have h3 : s - b ≤ s ^ 2 / b := by rw [le_div_iff₀ hb]; exact h2
    linarith

/-- **Moment truncation.**  `W ≤ E X`, `E X² ≤ C W²` whenever `0 < L`, `0 ≤ L ≤ W`, `0 < B`
and `B L ≤ a` give `L (1 - C/B) ≤ E min(X, a)`. -/
theorem trunc_mean {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω)
    {W L C B a : ℝ} (hW : W ≤ mean P X) (hL0 : 0 ≤ L) (hLW : L ≤ W)
    (hsq : 0 < L → mean P (fun ω => X ω ^ 2) ≤ C * W ^ 2) (hB : 0 < B) (ha : B * L ≤ a) :
    L * (1 - C / B) ≤ mean P (fun ω => min (X ω) a) := by
  rcases hL0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    have ha0 : 0 ≤ a := by rw [← h0, mul_zero] at ha; exact ha
    exact sum_nonneg fun ω _ => mul_nonneg (hP ω) (le_min (hX ω) ha0)
  have hW0 : 0 < W := hpos.trans_le hLW
  have hpt : ∀ ω, L / W * X ω - L / (W ^ 2 * B) * X ω ^ 2 ≤ min (X ω) a := by
    intro ω
    have hs : 0 ≤ X ω / W := div_nonneg (hX ω) hW0.le
    have h2 : L * (X ω / W - (X ω / W) ^ 2 / B) ≤ L * min (X ω / W) B :=
      mul_le_mul_of_nonneg_left (min_ge_sub_sq hs hB) hpos.le
    have h3 : L * min (X ω / W) B ≤ min (X ω) a := by
      refine le_min ?_ ?_
      · calc L * min (X ω / W) B ≤ L * (X ω / W) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hpos.le
          _ = (L / W) * X ω := by ring
          _ ≤ 1 * X ω := mul_le_mul_of_nonneg_right ((div_le_one hW0).mpr hLW) (hX ω)
          _ = X ω := one_mul _
      · calc L * min (X ω / W) B ≤ L * B := mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
          _ ≤ a := by linarith
    have h4 : L / W * X ω - L / (W ^ 2 * B) * X ω ^ 2 = L * (X ω / W - (X ω / W) ^ 2 / B) := by
      field_simp
    linarith
  have hm := mean_mono hP hpt
  have hlin : mean P (fun ω => L / W * X ω - L / (W ^ 2 * B) * X ω ^ 2) =
      L / W * mean P X - L / (W ^ 2 * B) * mean P (fun ω => X ω ^ 2) :=
    mean_lin P X (fun ω => X ω ^ 2) _ _
  rw [hlin] at hm
  have e1 : L ≤ L / W * mean P X := by
    calc L = L / W * W := by field_simp
      _ ≤ L / W * mean P X := mul_le_mul_of_nonneg_left hW (by positivity)
  have e2 : L / (W ^ 2 * B) * mean P (fun ω => X ω ^ 2) ≤ L * C / B := by
    calc _ ≤ L / (W ^ 2 * B) * (C * W ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq hpos) (by positivity)
      _ = L * C / B := by field_simp
  have e3 : L * (1 - C / B) = L - L * C / B := by ring
  linarith

end Mean

/-! ### Deletions on one outcome -/

section Delete
variable {ι : Type*}

/-- The two bounds of `eq:cap` on the retained labels `T`. -/
def Cap (X : ι → ℝ) (T : Finset ι) (a b : ℝ) : Prop :=
  b ≤ ∑ i ∈ T, X i ∧ ∑ i ∈ T, X i ^ 2 ≤ (1 + a) * ∑ i ∈ T, X i - b

/-- `x² + min(x,a) ≤ (1+a) x` for `0 ≤ x ≤ 1`. -/
lemma sq_add_min_le {x a : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 + min x a ≤ (1 + a) * x := by
  rcases le_total x a with h | h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 h)]

/-- **Deletions.**  If `Λ ≤ ∑_{i ∈ S} min(X_i, a)` then for every `T ⊆ S` with `|S \ T| ≤ k`
the truncated sum on `T` is at least `Λ - k a`, and `Cap X T a (Λ - k a)`. -/
theorem delete_bound {S T : Finset ι} (hTS : T ⊆ S) {k : ℕ} (hk : (S \ T).card ≤ k)
    {X : ι → ℝ} (hX0 : ∀ i ∈ S, 0 ≤ X i) (hX1 : ∀ i ∈ S, X i ≤ 1) {a Λ : ℝ} (ha : 0 ≤ a)
    (hΛ : Λ ≤ ∑ i ∈ S, min (X i) a) :
    Λ - k * a ≤ ∑ i ∈ T, min (X i) a ∧ Cap X T a (Λ - k * a) := by
  have hsplit := sum_sdiff hTS (f := fun i => min (X i) a)
  have hdel : ∑ i ∈ S \ T, min (X i) a ≤ k * a := by
    calc ∑ i ∈ S \ T, min (X i) a ≤ ∑ i ∈ S \ T, a := sum_le_sum fun i _ => min_le_right _ _
      _ = (S \ T).card * a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha
  have h1 : Λ - k * a ≤ ∑ i ∈ T, min (X i) a := by linarith
  have h2 : ∑ i ∈ T, min (X i) a ≤ ∑ i ∈ T, X i := sum_le_sum fun i _ => min_le_left _ _
  have h3 : ∑ i ∈ T, X i ^ 2 + ∑ i ∈ T, min (X i) a ≤ (1 + a) * ∑ i ∈ T, X i := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i hi => sq_add_min_le (hX0 i (hTS hi)) (hX1 i (hTS hi))
  exact ⟨h1, h1.trans h2, by linarith⟩

end Delete

/-! ### Abstract finite form of `eq:cap` -/

section Abstract
variable {Ω ι : Type*} [Fintype Ω]

/-- **Mean of the truncated sum.**  Under the hypotheses of the proof of `eq:cap`,
`q e^{-R} (1 - C/B) ≤ E ∑_{i ∈ S} min(X_i, a)`. -/
theorem mean_trunc_sum {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (S : Finset ι) (t : ι → ℝ)
    (X : Ω → ι → ℝ) (hX0 : ∀ ω i, 0 ≤ X ω i) {R C B a : ℝ}
    (ht : ∑ i ∈ S, t i ≤ S.card * R)
    (hmean : ∀ i ∈ S, exp (-t i) ≤ mean P (fun ω => X ω i))
    (hsq : ∀ i ∈ S, t i < 1 + R → mean P (fun ω => X ω i ^ 2) ≤ C * exp (-t i) ^ 2)
    (hB : 0 < B) (hCB : C ≤ B) (ha : ∀ i ∈ S, B * tang R (t i) ≤ a) :
    S.card * exp (-R) * (1 - C / B) ≤ mean P (fun ω => ∑ i ∈ S, min (X ω i) a) := by
  have hc : 0 ≤ 1 - C / B := sub_nonneg.2 ((div_le_one hB).mpr hCB)
  rw [mean_sum]
  calc (S.card : ℝ) * exp (-R) * (1 - C / B) ≤ (∑ i ∈ S, tang R (t i)) * (1 - C / B) :=
        mul_le_mul_of_nonneg_right (tang_sum S t ht) hc
    _ = ∑ i ∈ S, tang R (t i) * (1 - C / B) := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun i hi =>
        trunc_mean hP (fun ω => hX0 ω i) (hmean i hi) (tang_nonneg R (t i)) (tang_le_exp R (t i))
          (fun hpos => hsq i hi (lt_of_tang_pos hpos)) hB (ha i hi)

/-- **Abstract `eq:cap`.**  On every outcome `ω` whose truncated sum is at least its mean minus
`e`, simultaneously for every deletion of at most `k` labels,
`Cap (X ω) T a (q e^{-R} (1 - C/B) - e - k a)`. -/
theorem cap_abstract {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (S : Finset ι) (t : ι → ℝ)
    (X : Ω → ι → ℝ) (hX0 : ∀ ω i, 0 ≤ X ω i) (hX1 : ∀ ω i, X ω i ≤ 1) {R C B a e : ℝ} (k : ℕ)
    (ht : ∑ i ∈ S, t i ≤ S.card * R)
    (hmean : ∀ i ∈ S, exp (-t i) ≤ mean P (fun ω => X ω i))
    (hsq : ∀ i ∈ S, t i < 1 + R → mean P (fun ω => X ω i ^ 2) ≤ C * exp (-t i) ^ 2)
    (hB : 0 < B) (hCB : C ≤ B) (ha : ∀ i ∈ S, B * tang R (t i) ≤ a) (ha0 : 0 ≤ a) (ω : Ω)
    (hdev : mean P (fun ω => ∑ i ∈ S, min (X ω i) a) - e ≤ ∑ i ∈ S, min (X ω i) a) :
    ∀ T ⊆ S, (S \ T).card ≤ k →
      Cap (X ω) T a (S.card * exp (-R) * (1 - C / B) - e - k * a) := by
  intro T hTS hk
  have hm := mean_trunc_sum hP S t X hX0 ht hmean hsq hB hCB ha
  exact (delete_bound hTS hk (fun i _ => hX0 ω i) (fun i _ => hX1 ω i) ha0
    (Λ := S.card * exp (-R) * (1 - C / B) - e) (by linarith)).2

/-- **Abstract `eq:cap`, probability form.**  The weight of outcomes on which some deletion of at
most `k` labels violates `Cap` is at most the weight of a downward deviation larger than `e`. -/
theorem cap_abstract_prob {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (S : Finset ι) (t : ι → ℝ)
    (X : Ω → ι → ℝ) (hX0 : ∀ ω i, 0 ≤ X ω i) (hX1 : ∀ ω i, X ω i ≤ 1) {R C B a e : ℝ} (k : ℕ)
    (ht : ∑ i ∈ S, t i ≤ S.card * R)
    (hmean : ∀ i ∈ S, exp (-t i) ≤ mean P (fun ω => X ω i))
    (hsq : ∀ i ∈ S, t i < 1 + R → mean P (fun ω => X ω i ^ 2) ≤ C * exp (-t i) ^ 2)
    (hB : 0 < B) (hCB : C ≤ B) (ha : ∀ i ∈ S, B * tang R (t i) ≤ a) (ha0 : 0 ≤ a) :
    ∑ ω ∈ univ.filter (fun ω => ∃ T ⊆ S, (S \ T).card ≤ k ∧
        ¬ Cap (X ω) T a (S.card * exp (-R) * (1 - C / B) - e - k * a)), P ω ≤
      ∑ ω ∈ univ.filter (fun ω => ∑ i ∈ S, min (X ω i) a <
        mean P (fun ω => ∑ i ∈ S, min (X ω i) a) - e), P ω := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hP ω
  intro ω
  simp only [mem_filter, mem_univ, true_and]
  rintro ⟨T, hTS, hk, hbad⟩
  by_contra hlt
  exact hbad (cap_abstract hP S t X hX0 hX1 k ht hmean hsq hB hCB ha ha0 ω (not_lt.mp hlt)
    T hTS hk)

end Abstract

/-! ### The log sum -/

section Log

/-- `-log(1-p) ≤ p + p²/(2(1-ρ))` for `0 ≤ p ≤ ρ < 1`. -/
lemma neg_log_le {p ρ : ℝ} (hp0 : 0 ≤ p) (hpρ : p ≤ ρ) (hρ : ρ < 1) :
    -log (1 - p) ≤ p + p ^ 2 / (2 * (1 - ρ)) := by
  have hp1 : p < 1 := hpρ.trans_lt hρ
  have habs : |p| < 1 := by rw [abs_of_nonneg hp0]; exact hp1
  have hf := hasSum_pow_div_log_of_abs_lt_one habs
  have hg1 : HasSum (fun n : ℕ => p ^ (n + 1) / 2) (p * (1 - p)⁻¹ / 2) := by
    have h := ((hasSum_geometric_of_lt_one hp0 hp1).mul_left p).div_const 2
    have e : (fun n : ℕ => p ^ (n + 1) / 2) = fun n => p * p ^ n / 2 :=
      funext fun n => by rw [pow_succ']
    rw [e]
    exact h
  have hg2 : HasSum (fun n : ℕ => if n = 0 then p / 2 else 0) (p / 2) := hasSum_ite_eq 0 (p / 2)
  have hterm : ∀ n : ℕ, p ^ (n + 1) / ((n : ℝ) + 1) ≤
      p ^ (n + 1) / 2 + (if n = 0 then p / 2 else 0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_add, pow_one, div_one, ↓reduceIte]
      linarith
    · rw [ite_eq_right hn.ne', add_zero]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_le_div_of_nonneg_left (pow_nonneg hp0 _) two_pos (by linarith)
  have hle := hasSum_le hterm hf (hg1.add hg2)
  have h1p : 0 < 1 - p := by linarith
  have heq : p * (1 - p)⁻¹ / 2 + p / 2 = p + p ^ 2 / (2 * (1 - p)) := by
    field_simp
    ring
  have hden : p ^ 2 / (2 * (1 - p)) ≤ p ^ 2 / (2 * (1 - ρ)) :=
    div_le_div_of_nonneg_left (sq_nonneg p) (by linarith) (by linarith)
  linarith

/-- `p ≤ -log(1-p)` for `p < 1`. -/
lemma le_neg_log {p : ℝ} (hp1 : p < 1) : p ≤ -log (1 - p) := by
  have := log_le_sub_one_of_pos (by linarith : 0 < 1 - p)
  linarith

variable {J ι : Type*} [Fintype J]

/-- `t_i = -∑_j log(1 - p_{ji})`. -/
def tlog (p : J → ι → ℝ) (i : ι) : ℝ := -∑ j, log (1 - p j i)

lemma exp_neg_tlog (p : J → ι → ℝ) (hp1 : ∀ j i, p j i < 1) (i : ι) :
    exp (-tlog p i) = ∏ j, (1 - p j i) := by
  unfold tlog
  rw [neg_neg, exp_sum]
  exact prod_congr rfl fun j _ => exp_log (by linarith [hp1 j i])

lemma sum_le_tlog (p : J → ι → ℝ) (hp1 : ∀ j i, p j i < 1) (i : ι) :
    ∑ j, p j i ≤ tlog p i := by
  unfold tlog
  rw [← sum_neg_distrib]
  exact sum_le_sum fun j _ => le_neg_log (hp1 j i)

lemma tlog_nonneg (p : J → ι → ℝ) (hp0 : ∀ j i, 0 ≤ p j i) (hp1 : ∀ j i, p j i < 1) (i : ι) :
    0 ≤ tlog p i :=
  (sum_nonneg fun j _ => hp0 j i).trans (sum_le_tlog p hp1 i)

/-- **Log sum.**  `∑_{i ∈ S} t_i ≤ ∑_{i ∈ S} ∑_j p_{ji} + (∑_{i ∈ S} ∑_j p_{ji}²)/(2(1-ρ))`. -/
theorem sum_tlog_le (p : J → ι → ℝ) (S : Finset ι) {ρ : ℝ} (hp0 : ∀ j i, 0 ≤ p j i)
    (hpρ : ∀ j i, p j i ≤ ρ) (hρ : ρ < 1) :
    ∑ i ∈ S, tlog p i ≤
      ∑ i ∈ S, ∑ j, p j i + (∑ i ∈ S, ∑ j, p j i ^ 2) / (2 * (1 - ρ)) := by
  unfold tlog
  rw [sum_div, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_div, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_le_sum fun j _ => neg_log_le (hp0 j i) (hpρ j i) hρ

/-- **The paper's `R`.**  With `s₂ = v d/ℓ` and `ρ = A/ℓ`, the choice
`R = (d/q)(1 + v/(2ℓ(1-A/ℓ)))` satisfies `d + s₂/(2(1-ρ)) = q R`. -/
lemma paper_R {d v ℓ A q : ℝ} (hq : q ≠ 0) (hl : ℓ ≠ 0) :
    d + v * d / ℓ / (2 * (1 - A / ℓ)) = q * (d / q * (1 + v / (2 * ℓ * (1 - A / ℓ)))) := by
  field_simp

end Log

/-! ### Independent children: the product model -/

section Product
variable {J ι : Type*} [Fintype J] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)]

/-- Product weights on `∀ j, Ωc j`. -/
def prodP (μ : ∀ j, Ωc j → ℝ) (ω : ∀ j, Ωc j) : ℝ := ∏ j, μ j (ω j)

lemma prodP_nonneg (μ : ∀ j, Ωc j → ℝ) (hμ0 : ∀ j x, 0 ≤ μ j x) (ω : ∀ j, Ωc j) :
    0 ≤ prodP μ ω :=
  prod_nonneg fun j _ => hμ0 j (ω j)

/-- **Independence.**  `E ∏_j f_j(ω_j) = ∏_j E f_j` under product weights. -/
theorem mean_prod (μ : ∀ j, Ωc j → ℝ) (f : ∀ j, Ωc j → ℝ) :
    mean (prodP μ) (fun ω => ∏ j, f j (ω j)) = ∏ j, ∑ x, μ j x * f j x := by
  unfold mean prodP
  calc ∑ ω : (∀ j, Ωc j), (∏ j, μ j (ω j)) * ∏ j, f j (ω j) =
        ∑ ω : (∀ j, Ωc j), ∏ j, (μ j (ω j) * f j (ω j)) :=
        sum_congr rfl fun ω _ => prod_mul_distrib.symm
    _ = ∏ j, ∑ x, μ j x * f j x := (Fintype.prod_sum fun j x => μ j x * f j x).symm

lemma sum_prodP (μ : ∀ j, Ωc j → ℝ) (hμ1 : ∀ j, ∑ x, μ j x = 1) :
    ∑ ω, prodP μ ω = 1 := by
  unfold prodP
  calc ∑ ω : (∀ j, Ωc j), ∏ j, μ j (ω j) = ∏ j, ∑ x, μ j x := (Fintype.prod_sum μ).symm
    _ = 1 := by rw [prod_congr rfl fun j _ => hμ1 j, prod_const_one]

variable (μ : ∀ j, Ωc j → ℝ) (h : ∀ j, Ωc j → ι → ℝ)

/-- `p_{ji} = E h_{ji}`. -/
def pm (j : J) (i : ι) : ℝ := ∑ x, μ j x * h j x i

/-- `X_i = ∏_j (1 - h_{ji})`. -/
def Xp (ω : ∀ j, Ωc j) (i : ι) : ℝ := ∏ j, (1 - h j (ω j) i)

variable {μ h}

lemma pm_nonneg (hμ0 : ∀ j x, 0 ≤ μ j x) (hh0 : ∀ j x i, 0 ≤ h j x i) (j : J) (i : ι) :
    0 ≤ pm μ h j i :=
  sum_nonneg fun x _ => mul_nonneg (hμ0 j x) (hh0 j x i)

lemma pm_le (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) {ρ : ℝ}
    (hhρ : ∀ j x i, h j x i ≤ ρ) (j : J) (i : ι) : pm μ h j i ≤ ρ := by
  unfold pm
  calc ∑ x, μ j x * h j x i ≤ ∑ x, μ j x * ρ :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hhρ j x i) (hμ0 j x)
    _ = ρ := by rw [← sum_mul, hμ1, one_mul]

/-- If each child's vector has total mass at most one on `S`, then `∑_{i ∈ S} ∑_j p_{ji} ≤ |J|`. -/
lemma sum_pm_le_card (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) (S : Finset ι)
    (hmass : ∀ j x, ∑ i ∈ S, h j x i ≤ 1) :
    ∑ i ∈ S, ∑ j, pm μ h j i ≤ Fintype.card J := by
  rw [sum_comm]
  have hj : ∀ j, ∑ i ∈ S, pm μ h j i ≤ 1 := by
    intro j
    unfold pm
    rw [sum_comm]
    calc ∑ x, ∑ i ∈ S, μ j x * h j x i = ∑ x, μ j x * ∑ i ∈ S, h j x i :=
          sum_congr rfl fun x _ => (mul_sum _ _ _).symm
      _ ≤ ∑ x, μ j x * 1 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmass j x) (hμ0 j x)
      _ = 1 := by rw [← sum_mul, hμ1, one_mul]
  calc ∑ j, ∑ i ∈ S, pm μ h j i ≤ ∑ _j : J, (1 : ℝ) := sum_le_sum fun j _ => hj j
    _ = Fintype.card J := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

lemma Xp_nonneg {ρ : ℝ} (hρ : ρ ≤ 1) (hhρ : ∀ j x i, h j x i ≤ ρ) (ω : ∀ j, Ωc j) (i : ι) :
    0 ≤ Xp h ω i :=
  prod_nonneg fun j _ => by linarith [hhρ j (ω j) i]

lemma Xp_le_one (hh0 : ∀ j x i, 0 ≤ h j x i) {ρ : ℝ} (hρ : ρ ≤ 1)
    (hhρ : ∀ j x i, h j x i ≤ ρ) (ω : ∀ j, Ωc j) (i : ι) : Xp h ω i ≤ 1 :=
  prod_le_one₀ (fun j _ => by linarith [hhρ j (ω j) i]) fun j _ => by linarith [hh0 j (ω j) i]

/-- **First moment.**  `E X_i = ∏_j (1 - p_{ji})`. -/
theorem mean_Xp (hμ1 : ∀ j, ∑ x, μ j x = 1) (i : ι) :
    mean (prodP μ) (fun ω => Xp h ω i) = ∏ j, (1 - pm μ h j i) := by
  unfold Xp
  rw [mean_prod μ (fun j x => 1 - h j x i)]
  refine prod_congr rfl fun j _ => ?_
  unfold pm
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, hμ1]

/-- **One factor of the second moment.**  `E (1-h)² ≤ (1-p)² exp(2ρ p)` for `0 ≤ h ≤ ρ ≤ 1/4`. -/
lemma factor_sq_le (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4) (hh0 : ∀ j x i, 0 ≤ h j x i) (hhρ : ∀ j x i, h j x i ≤ ρ)
    (j : J) (i : ι) :
    ∑ x, μ j x * (1 - h j x i) ^ 2 ≤ (1 - pm μ h j i) ^ 2 * exp (2 * ρ * pm μ h j i) := by
  have hP0 := pm_nonneg hμ0 hh0 j i
  have hPρ := pm_le hμ0 hμ1 hhρ j i
  set P := pm μ h j i with hP
  have hexp : ∑ x, μ j x * (1 - h j x i) ^ 2 = 1 - 2 * P + ∑ x, μ j x * h j x i ^ 2 := by
    have e : ∀ x, μ j x * (1 - h j x i) ^ 2 =
        μ j x - 2 * (μ j x * h j x i) + μ j x * h j x i ^ 2 := fun x => by ring
    rw [sum_congr rfl fun x _ => e x, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ1, hP, pm]
  have hsq : ∑ x, μ j x * h j x i ^ 2 ≤ ρ * P := by
    rw [hP, pm, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have := mul_le_mul_of_nonneg_left (hhρ j x i) (mul_nonneg (hμ0 j x) (hh0 j x i))
    nlinarith
  have hq : 0 ≤ 2 * (1 - P) ^ 2 - 1 := by nlinarith
  have hpoly : 1 - 2 * P + ρ * P ≤ (1 - P) ^ 2 * (1 + 2 * ρ * P) := by
    nlinarith [mul_nonneg (mul_nonneg hρ0 hP0) hq, sq_nonneg P]
  have hexp2 : (1 - P) ^ 2 * (1 + 2 * ρ * P) ≤ (1 - P) ^ 2 * exp (2 * ρ * P) :=
    mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (2 * ρ * P)]) (sq_nonneg _)
  rw [hexp]
  linarith

/-- **Second moment.**  `E X_i² ≤ (∏_j (1-p_{ji}))² exp(2ρ ∑_j p_{ji})`. -/
theorem mean_Xp_sq_le (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 4) (hh0 : ∀ j x i, 0 ≤ h j x i) (hhρ : ∀ j x i, h j x i ≤ ρ) (i : ι) :
    mean (prodP μ) (fun ω => Xp h ω i ^ 2) ≤
      (∏ j, (1 - pm μ h j i)) ^ 2 * exp (2 * ρ * ∑ j, pm μ h j i) := by
  have e1 : mean (prodP μ) (fun ω => Xp h ω i ^ 2) =
      mean (prodP μ) (fun ω => ∏ j, (1 - h j (ω j) i) ^ 2) := by
    unfold Xp
    simp_rw [prod_pow]
  rw [e1, mean_prod μ (fun j x => (1 - h j x i) ^ 2), ← prod_pow, mul_sum, exp_sum,
    ← prod_mul_distrib]
  exact prod_le_prod₀ (fun j _ => sum_nonneg fun x _ => mul_nonneg (hμ0 j x) (sq_nonneg _))
    fun j _ => factor_sq_le hμ0 hμ1 hρ0 hρ hh0 hhρ j i

/-! ### The integrated window statement -/

section Window
variable (hμ0 : ∀ j x, 0 ≤ μ j x) (hμ1 : ∀ j, ∑ x, μ j x = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
  (hρ : ρ ≤ 1 / 4) (hh0 : ∀ j x i, 0 ≤ h j x i) (hhρ : ∀ j x i, h j x i ≤ ρ)
include hμ0 hμ1 hρ0 hρ hh0 hhρ

lemma window_ht (S : Finset ι) {d s₂ R : ℝ} (hd : ∑ i ∈ S, ∑ j, pm μ h j i ≤ d)
    (hs₂ : ∑ i ∈ S, ∑ j, pm μ h j i ^ 2 ≤ s₂) (hR : d + s₂ / (2 * (1 - ρ)) ≤ S.card * R) :
    ∑ i ∈ S, tlog (pm μ h) i ≤ S.card * R := by
  have hρ1 : ρ < 1 := by linarith
  have h1 := sum_tlog_le (pm μ h) S (pm_nonneg hμ0 hh0) (pm_le hμ0 hμ1 hhρ) hρ1
  have h2 : (∑ i ∈ S, ∑ j, pm μ h j i ^ 2) / (2 * (1 - ρ)) ≤ s₂ / (2 * (1 - ρ)) :=
    div_le_div_of_nonneg_right hs₂ (by linarith)
  linarith

lemma window_pm_lt (j : J) (i : ι) : pm μ h j i < 1 :=
  (pm_le hμ0 hμ1 hhρ j i).trans_lt (by linarith)

lemma window_mean (i : ι) :
    exp (-tlog (pm μ h) i) = mean (prodP μ) (fun ω => Xp h ω i) := by
  rw [mean_Xp hμ1, exp_neg_tlog _ (window_pm_lt hμ0 hμ1 hρ0 hρ hh0 hhρ)]

lemma window_sq {R : ℝ} (i : ι) (hi : tlog (pm μ h) i < 1 + R) :
    mean (prodP μ) (fun ω => Xp h ω i ^ 2) ≤
      exp (2 * ρ * (1 + R)) * exp (-tlog (pm μ h) i) ^ 2 := by
  have h1 := mean_Xp_sq_le hμ0 hμ1 hρ0 hρ hh0 hhρ i
  have hs := sum_le_tlog (pm μ h) (window_pm_lt hμ0 hμ1 hρ0 hρ hh0 hhρ) i
  have h2 : exp (2 * ρ * ∑ j, pm μ h j i) ≤ exp (2 * ρ * (1 + R)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  rw [exp_neg_tlog _ (window_pm_lt hμ0 hμ1 hρ0 hρ hh0 hhρ)]
  calc _ ≤ (∏ j, (1 - pm μ h j i)) ^ 2 * exp (2 * ρ * ∑ j, pm μ h j i) := h1
    _ ≤ (∏ j, (1 - pm μ h j i)) ^ 2 * exp (2 * ρ * (1 + R)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := mul_comm _ _

/-- **`eq:cap` in the window, integrated finite form.**  Independent children `j` with
preliminary outcome laws `μ j` produce vectors `h j x` with entries in `[0, ρ]`, `ρ ≤ 1/4`;
`p_{ji} = E h_{ji}`, `X_i = ∏_j (1 - h_{ji})`, `t_i = -∑_j log(1 - p_{ji})`.  Assume
`∑_{i ∈ S} ∑_j p_{ji} ≤ d`, `∑_{i ∈ S} ∑_j p_{ji}² ≤ s₂`, `d + s₂/(2(1-ρ)) ≤ q R` with `q = |S|`,
`0 ≤ 1 + R`, `exp(2ρ(1+R)) ≤ B` and `B e^{-R} (1+R) ≤ a`.  Then on every outcome whose truncated
sum `∑_{i ∈ S} min(X_i, a)` is at least its mean minus `e`, every `T ⊆ S` with `|S \ T| ≤ k` has
`b ≤ ∑_T X_i` and `∑_T X_i² ≤ (1+a) ∑_T X_i - b` for
`b = q e^{-R} (1 - exp(2ρ(1+R))/B) - e - k a`. -/
theorem cap_window (S : Finset ι) {d s₂ R B a e : ℝ} (k : ℕ)
    (hd : ∑ i ∈ S, ∑ j, pm μ h j i ≤ d) (hs₂ : ∑ i ∈ S, ∑ j, pm μ h j i ^ 2 ≤ s₂)
    (hR : d + s₂ / (2 * (1 - ρ)) ≤ S.card * R) (hR0 : 0 ≤ 1 + R)
    (hB : exp (2 * ρ * (1 + R)) ≤ B) (ha : B * (exp (-R) * (1 + R)) ≤ a) (ω : ∀ j, Ωc j)
    (hdev : mean (prodP μ) (fun ω => ∑ i ∈ S, min (Xp h ω i) a) - e ≤
      ∑ i ∈ S, min (Xp h ω i) a) :
    ∀ T ⊆ S, (S \ T).card ≤ k →
      Cap (Xp h ω) T a (S.card * exp (-R) * (1 - exp (2 * ρ * (1 + R)) / B) - e - k * a) := by
  have hρ1 : ρ ≤ 1 := by linarith
  have hBpos : 0 < B := (exp_pos _).trans_le hB
  have ha0 : 0 ≤ a := le_trans (mul_nonneg hBpos.le (mul_nonneg (exp_pos _).le hR0)) ha
  exact cap_abstract (prodP_nonneg μ hμ0) S (tlog (pm μ h)) (Xp h) (Xp_nonneg hρ1 hhρ)
    (Xp_le_one hh0 hρ1 hhρ) k (window_ht hμ0 hμ1 hρ0 hρ hh0 hhρ S hd hs₂ hR)
    (fun i _ => (window_mean hμ0 hμ1 hρ0 hρ hh0 hhρ i).le)
    (fun i _ hi => window_sq hμ0 hμ1 hρ0 hρ hh0 hhρ i hi) hBpos hB
    (fun i _ => (mul_le_mul_of_nonneg_left
      (tang_le (tlog_nonneg _ (pm_nonneg hμ0 hh0) (window_pm_lt hμ0 hμ1 hρ0 hρ hh0 hhρ) i) hR0)
      hBpos.le).trans ha) ha0 ω hdev

/-- **`eq:cap` in the window, probability form.**  Same hypotheses as `cap_window`.  The
probability that some deletion of at most `k` labels violates `Cap` is at most the probability
that the truncated sum falls more than `e` below its mean. -/
theorem cap_window_prob (S : Finset ι) {d s₂ R B a e : ℝ} (k : ℕ)
    (hd : ∑ i ∈ S, ∑ j, pm μ h j i ≤ d) (hs₂ : ∑ i ∈ S, ∑ j, pm μ h j i ^ 2 ≤ s₂)
    (hR : d + s₂ / (2 * (1 - ρ)) ≤ S.card * R) (hR0 : 0 ≤ 1 + R)
    (hB : exp (2 * ρ * (1 + R)) ≤ B) (ha : B * (exp (-R) * (1 + R)) ≤ a) :
    ∑ ω ∈ univ.filter (fun ω => ∃ T ⊆ S, (S \ T).card ≤ k ∧
        ¬ Cap (Xp h ω) T a (S.card * exp (-R) * (1 - exp (2 * ρ * (1 + R)) / B) - e - k * a)),
        prodP μ ω ≤
      ∑ ω ∈ univ.filter (fun ω => ∑ i ∈ S, min (Xp h ω i) a <
        mean (prodP μ) (fun ω => ∑ i ∈ S, min (Xp h ω i) a) - e), prodP μ ω := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => prodP_nonneg μ hμ0 ω
  intro ω
  simp only [mem_filter, mem_univ, true_and]
  rintro ⟨T, hTS, hk, hbad⟩
  by_contra hlt
  exact hbad (cap_window hμ0 hμ1 hρ0 hρ hh0 hhρ S k hd hs₂ hR hR0 hB ha ω (not_lt.mp hlt)
    T hTS hk)

end Window

end Product

end Clipped44

#print axioms Clipped44.tang_le_exp
#print axioms Clipped44.tang_sum
#print axioms Clipped44.lt_of_tang_pos
#print axioms Clipped44.tang_le
#print axioms Clipped44.min_ge_sub_sq
#print axioms Clipped44.trunc_mean
#print axioms Clipped44.sq_add_min_le
#print axioms Clipped44.delete_bound
#print axioms Clipped44.mean_trunc_sum
#print axioms Clipped44.cap_abstract
#print axioms Clipped44.cap_abstract_prob
#print axioms Clipped44.neg_log_le
#print axioms Clipped44.le_neg_log
#print axioms Clipped44.exp_neg_tlog
#print axioms Clipped44.sum_le_tlog
#print axioms Clipped44.sum_tlog_le
#print axioms Clipped44.paper_R
#print axioms Clipped44.mean_prod
#print axioms Clipped44.sum_prodP
#print axioms Clipped44.sum_pm_le_card
#print axioms Clipped44.mean_Xp
#print axioms Clipped44.factor_sq_le
#print axioms Clipped44.mean_Xp_sq_le
#print axioms Clipped44.cap_window
#print axioms Clipped44.cap_window_prob
