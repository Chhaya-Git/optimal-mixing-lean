module
public import Mathlib

@[expose] public section

/-! Finite scalar steps behind the large-ratio tilts.

* Many §5, "A sharper rate when all loads are small": at one site, raise the
  multipliers of the high names `H` together to `z i = max 1 (b i / (Λ (1 - y)))`,
  `y = ∑_{i ∈ H} b i < 1`. The log moment increment is at most `-log (1 - y)`,
  and the net variational gain is at least
  `∑ b log (b/p) + (1 - y) log (1 - y) - ∑ b log (Λ/p)`.
  Proved for one conditional law (`r i ≤ Λ`, or the odds form `r i ≤ Λ r₀`) and
  for an arbitrary finite family of backgrounds carrying arbitrary other tilts,
  where the bound is on the ratio of total tilted to untilted mass.
* Bits §2, "Extending the tilt": a binary site whose odds before its own
  multiplier are at most `λ` under every background has log moment increment at
  most `λ (t - s)` when its multiplier goes from `s` to `t`, and at most
  `α λ (t - s)` for the powered multipliers `s ^ α → t ^ α` with `1 ≤ s`.

Positivity used: `0 < Λ`, `y < 1`, and `0 < b i`, `0 < p i` on `H` only (the
moment bounds need just `0 ≤ b i`). Conditional probabilities and weights are
only assumed nonnegative; the total untilted mass is assumed positive where a
logarithm of it is taken. -/
noncomputable section
open Finset Real
namespace PaperB.Ratio

variable {I : Type*}

/-- The raised multiplier of Many §5. Only its values on `H` are used. -/
def zt (b : I → ℝ) (Λ y : ℝ) (i : I) : ℝ := max 1 (b i / (Λ * (1 - y)))

lemma one_le_zt (b : I → ℝ) (Λ y : ℝ) (i : I) : 1 ≤ zt b Λ y i := le_max_left _ _

lemma zt_pos (b : I → ℝ) (Λ y : ℝ) (i : I) : 0 < zt b Λ y i :=
  one_pos.trans_le (one_le_zt b Λ y i)

/-- Linear cost of one raised multiplier at the maximal odds. -/
lemma odds_mul_zt_sub_one {b : I → ℝ} {Λ y : ℝ} (hΛ : 0 < Λ) (hy : y < 1)
    {i : I} (hb : 0 ≤ b i) : Λ * (zt b Λ y i - 1) ≤ b i / (1 - y) := by
  have h1y : 0 < 1 - y := by linarith
  have hx : 0 ≤ b i / (Λ * (1 - y)) := div_nonneg hb (mul_pos hΛ h1y).le
  have hz : zt b Λ y i - 1 ≤ b i / (Λ * (1 - y)) := by
    unfold zt; rw [sub_le_iff_le_add]; exact max_le (by linarith) (by linarith)
  calc Λ * (zt b Λ y i - 1) ≤ Λ * (b i / (Λ * (1 - y))) :=
        mul_le_mul_of_nonneg_left hz hΛ.le
    _ = b i / (1 - y) := by field_simp

section OneSite

variable (H : Finset I) (b p r : I → ℝ) (Λ : ℝ)

/-- Sum of the linear tilt costs over `H`, for any `r i ≤ Λ` (no sign needed). -/
lemma sum_tilt_le (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 ≤ b i) (hr : ∀ i ∈ H, r i ≤ Λ) :
    ∑ i ∈ H, r i * (zt b Λ (∑ j ∈ H, b j) i - 1)
      ≤ (∑ i ∈ H, b i) / (1 - ∑ i ∈ H, b i) := by
  rw [sum_div]
  refine sum_le_sum fun i hi => ?_
  have hz := sub_nonneg.mpr (one_le_zt b Λ (∑ j ∈ H, b j) i)
  exact (mul_le_mul_of_nonneg_right (hr i hi) hz).trans
    (odds_mul_zt_sub_one hΛ hy (hb i hi))

/-- The tilted moment at one site lies in `[1, 1/(1-y)]`. -/
lemma moment_bounds (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 ≤ b i) (hr0 : ∀ i ∈ H, 0 ≤ r i) (hr : ∀ i ∈ H, r i ≤ Λ) :
    1 ≤ 1 + ∑ i ∈ H, r i * (zt b Λ (∑ j ∈ H, b j) i - 1) ∧
      1 + ∑ i ∈ H, r i * (zt b Λ (∑ j ∈ H, b j) i - 1)
        ≤ (1 - ∑ i ∈ H, b i)⁻¹ := by
  set y := ∑ i ∈ H, b i
  have h1y : 0 < 1 - y := by linarith
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun i hi =>
    mul_nonneg (hr0 i hi) (sub_nonneg.mpr (one_le_zt b Λ y i))), ?_⟩
  have h := sum_tilt_le H b r Λ hΛ hy hb hr
  have he : 1 + y / (1 - y) = (1 - y)⁻¹ := by field_simp; ring
  linarith

/-- Many §5: normalisation cost of the joint raise, one conditional law. -/
theorem log_moment_le (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 ≤ b i) (hr0 : ∀ i ∈ H, 0 ≤ r i) (hr : ∀ i ∈ H, r i ≤ Λ) :
    log (1 + ∑ i ∈ H, r i * (zt b Λ (∑ j ∈ H, b j) i - 1))
      ≤ -log (1 - ∑ i ∈ H, b i) := by
  obtain ⟨h1, h2⟩ := moment_bounds H b r Λ hΛ hy hb hr0 hr
  rw [← log_inv]
  exact log_le_log (one_pos.trans_le h1) h2

/-- Odds form `r i ≤ Λ r₀` with `r₀ ≤ 1` implies the hypothesis `r i ≤ Λ`. -/
theorem log_moment_le_odds (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 ≤ b i) (hr0 : ∀ i ∈ H, 0 ≤ r i) {r₀ : ℝ} (hr₀ : r₀ ≤ 1)
    (hr : ∀ i ∈ H, r i ≤ Λ * r₀) :
    log (1 + ∑ i ∈ H, r i * (zt b Λ (∑ j ∈ H, b j) i - 1))
      ≤ -log (1 - ∑ i ∈ H, b i) :=
  log_moment_le H b r Λ hΛ hy hb hr0 fun i hi =>
    (hr i hi).trans (by nlinarith)

/-- The log gain of the raised multipliers, before normalisation. -/
lemma sum_log_zt_ge (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 < b i) (hp : ∀ i ∈ H, 0 < p i) :
    ∑ i ∈ H, b i * log (b i / p i) - ∑ i ∈ H, b i * log (Λ / p i)
        - (∑ i ∈ H, b i) * log (1 - ∑ i ∈ H, b i)
      ≤ ∑ i ∈ H, b i * log (zt b Λ (∑ j ∈ H, b j) i) := by
  set y := ∑ i ∈ H, b i
  have h1y : 0 < 1 - y := by linarith
  rw [← sum_sub_distrib, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hbi := hb i hi
  have hpi := hp i hi
  have hq : 0 < b i / (Λ * (1 - y)) := div_pos hbi (mul_pos hΛ h1y)
  have hl := log_le_log hq (le_max_right 1 (b i / (Λ * (1 - y))))
  rw [log_div hbi.ne' (mul_pos hΛ h1y).ne', log_mul hΛ.ne' h1y.ne'] at hl
  rw [log_div hbi.ne' hpi.ne', log_div hΛ.ne' hpi.ne']
  have := mul_le_mul_of_nonneg_left hl hbi.le
  unfold zt
  nlinarith

/-- Many §5, one site: net variational gain of the joint raise on `H`,
including its normalisation cost. -/
theorem gain_ge (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 < b i) (hp : ∀ i ∈ H, 0 < p i)
    (hr0 : ∀ i ∈ H, 0 ≤ r i) (hr : ∀ i ∈ H, r i ≤ Λ) :
    ∑ i ∈ H, b i * log (b i / p i)
        + (1 - ∑ i ∈ H, b i) * log (1 - ∑ i ∈ H, b i)
        - ∑ i ∈ H, b i * log (Λ / p i)
      ≤ ∑ i ∈ H, b i * log (zt b Λ (∑ j ∈ H, b j) i)
        - log (1 + ∑ i ∈ H, r i * (zt b Λ (∑ j ∈ H, b j) i - 1)) := by
  have h1 := sum_log_zt_ge H b p Λ hΛ hy hb hp
  have h2 := log_moment_le H b r Λ hΛ hy (fun i hi => (hb i hi).le) hr0 hr
  linarith

end OneSite

section Backgrounds

/-! A finite family of backgrounds `ω`. At background `ω` the site carries
weight `w0 ω` on the zero symbol and `w ω i` on name `i`; these weights may
already include arbitrary tilts at other sites. The multiplier of name `i` is
`zt` on `H` and one elsewhere; the zero symbol keeps multiplier one. -/

variable {Ω : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- Untilted mass at background `ω`. -/
def mass (w0 : Ω → ℝ) (w : Ω → I → ℝ) (ω : Ω) : ℝ := w0 ω + ∑ i, w ω i

/-- Tilted mass at background `ω`. -/
def tmass (H : Finset I) (w0 : Ω → ℝ) (w : Ω → I → ℝ) (z : I → ℝ) (ω : Ω) : ℝ :=
  w0 ω + ∑ i, w ω i * (if i ∈ H then z i else 1)

omit [Fintype Ω] in
lemma tmass_eq (H : Finset I) (w0 : Ω → ℝ) (w : Ω → I → ℝ) (z : I → ℝ) (ω : Ω) :
    tmass H w0 w z ω = mass w0 w ω + ∑ i ∈ H, w ω i * (z i - 1) := by
  have h (i : I) : w ω i * (if i ∈ H then z i else 1)
      = w ω i + (if i ∈ H then w ω i * (z i - 1) else 0) := by
    split_ifs <;> ring
  simp only [tmass, mass, h, sum_add_distrib, sum_ite_mem, univ_inter]
  ring

variable (H : Finset I) (b : I → ℝ) (Λ : ℝ) (w0 : Ω → ℝ) (w : Ω → I → ℝ)

/-- Many §5 with backgrounds: if under every background each high name has
conditional probability at most `Λ` (`w ω i ≤ Λ · mass ω`), the total tilted
mass is at most `(1 - y)⁻¹` times the untilted mass, and at least it. -/
theorem total_tmass_bounds (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 ≤ b i) (hw : ∀ ω, ∀ i, 0 ≤ w ω i)
    (hwΛ : ∀ ω, ∀ i ∈ H, w ω i ≤ Λ * mass w0 w ω) (hm : ∀ ω, 0 ≤ mass w0 w ω) :
    ∑ ω, mass w0 w ω ≤ ∑ ω, tmass H w0 w (zt b Λ (∑ j ∈ H, b j)) ω ∧
      ∑ ω, tmass H w0 w (zt b Λ (∑ j ∈ H, b j)) ω
        ≤ (1 - ∑ i ∈ H, b i)⁻¹ * ∑ ω, mass w0 w ω := by
  set y := ∑ i ∈ H, b i
  set z := zt b Λ y
  have h1y : 0 < 1 - y := by linarith
  simp only [tmass_eq, sum_add_distrib]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun ω _ => sum_nonneg fun i _ =>
    mul_nonneg (hw ω i) (sub_nonneg.mpr (one_le_zt b Λ y i))), ?_⟩
  have hω (ω : Ω) : ∑ i ∈ H, w ω i * (z i - 1) ≤ mass w0 w ω * (y / (1 - y)) := by
    rcases (hm ω).eq_or_lt with h0 | hpos
    · have : ∀ i ∈ H, w ω i = 0 := fun i hi =>
        le_antisymm (by simpa [← h0] using hwΛ ω i hi) (hw ω i)
      rw [← h0, zero_mul, sum_eq_zero fun i hi => by rw [this i hi, zero_mul]]
    · -- divide by the background mass: conditional probabilities `≤ Λ`
      have key := sum_tilt_le H b (fun i => w ω i / mass w0 w ω) Λ hΛ hy hb
        fun i hi => (div_le_iff₀ hpos).mpr (by linarith [hwΛ ω i hi])
      have e : ∑ i ∈ H, w ω i * (z i - 1)
          = mass w0 w ω * ∑ i ∈ H, w ω i / mass w0 w ω * (z i - 1) := by
        rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left key hpos.le
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => hω ω
  rw [← sum_mul] at hs
  have he : (1 - y)⁻¹ = 1 + y / (1 - y) := by field_simp; ring
  rw [he]
  nlinarith [sum_nonneg fun ω (_ : ω ∈ univ) => hm ω]

/-- Many §5 with backgrounds: normalisation cost of the joint raise. -/
theorem log_total_ratio_le (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 ≤ b i) (hw : ∀ ω, ∀ i, 0 ≤ w ω i)
    (hwΛ : ∀ ω, ∀ i ∈ H, w ω i ≤ Λ * mass w0 w ω) (hm : ∀ ω, 0 ≤ mass w0 w ω)
    (hZ : 0 < ∑ ω, mass w0 w ω) :
    log (∑ ω, tmass H w0 w (zt b Λ (∑ j ∈ H, b j)) ω) - log (∑ ω, mass w0 w ω)
      ≤ -log (1 - ∑ i ∈ H, b i) := by
  obtain ⟨h1, h2⟩ := total_tmass_bounds H b Λ w0 w hΛ hy hb hw hwΛ hm
  have h1y : 0 < 1 - ∑ i ∈ H, b i := by linarith
  have := log_le_log (hZ.trans_le h1) h2
  rw [log_mul (inv_pos.mpr h1y).ne' hZ.ne', log_inv] at this
  linarith

omit [Fintype Ω] [DecidableEq I] in
/-- The odds form: `w ω i ≤ Λ · w0 ω` (probability of a name at most its odds
against zero), with nonnegative weights, implies the hypothesis above. -/
lemma odds_le_mass (hΛ : 0 < Λ) (hw : ∀ ω, ∀ i, 0 ≤ w ω i)
    (hodds : ∀ ω, ∀ i ∈ H, w ω i ≤ Λ * w0 ω) :
    ∀ ω, ∀ i ∈ H, w ω i ≤ Λ * mass w0 w ω := fun ω i hi =>
  (hodds ω i hi).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun j _ => hw ω j)) hΛ.le)

/-- Many §5 with backgrounds: net variational gain including normalisation. -/
theorem gain_ge_backgrounds (p : I → ℝ) (hΛ : 0 < Λ) (hy : ∑ i ∈ H, b i < 1)
    (hb : ∀ i ∈ H, 0 < b i) (hp : ∀ i ∈ H, 0 < p i) (hw : ∀ ω, ∀ i, 0 ≤ w ω i)
    (hwΛ : ∀ ω, ∀ i ∈ H, w ω i ≤ Λ * mass w0 w ω) (hm : ∀ ω, 0 ≤ mass w0 w ω)
    (hZ : 0 < ∑ ω, mass w0 w ω) :
    ∑ i ∈ H, b i * log (b i / p i)
        + (1 - ∑ i ∈ H, b i) * log (1 - ∑ i ∈ H, b i)
        - ∑ i ∈ H, b i * log (Λ / p i)
      ≤ ∑ i ∈ H, b i * log (zt b Λ (∑ j ∈ H, b j) i)
        - (log (∑ ω, tmass H w0 w (zt b Λ (∑ j ∈ H, b j)) ω)
            - log (∑ ω, mass w0 w ω)) := by
  have h1 := sum_log_zt_ge H b p Λ hΛ hy hb hp
  have h2 := log_total_ratio_le H b Λ w0 w hΛ hy (fun i hi => (hb i hi).le) hw hwΛ hm hZ
  linarith

end Backgrounds

section Extend

/-! Bits §2, extending the tilt at one binary site. Background `ω` has weight
`A ω` with the site vacant and `B ω` with it occupied, before this site's own
multiplier; both may include arbitrary tilts elsewhere. -/

variable {Ω : Type*} [Fintype Ω] (A B : Ω → ℝ) (lam : ℝ)

/-- Moment with this site's multiplier `t`. -/
def mom (t : ℝ) : ℝ := ∑ ω, (A ω + B ω * t)

/-- One-site increment: odds at most `lam` under every background. -/
theorem log_mom_incr_le (hA : ∀ ω, 0 ≤ A ω) (hB : ∀ ω, 0 ≤ B ω)
    (hodds : ∀ ω, B ω ≤ lam * A ω) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hM : 0 < mom A B s) :
    log (mom A B t) - log (mom A B s) ≤ lam * (t - s) := by
  -- the sign of `lam` is forced by positive mass, not assumed
  have hl : 0 ≤ lam := by
    by_contra hneg'
    have hneg : lam < 0 := lt_of_not_ge hneg'
    have h0 : mom A B s = 0 := sum_eq_zero fun ω _ => by
      have hA0 : A ω = 0 := le_antisymm (by nlinarith [hodds ω, hB ω]) (hA ω)
      have hB0 : B ω = 0 := le_antisymm (by nlinarith [hodds ω]) (hB ω)
      rw [hA0, hB0]; ring
    rw [h0] at hM
    exact lt_irrefl 0 hM
  have hlam : 0 ≤ lam * (t - s) := mul_nonneg hl (sub_nonneg.mpr hst)
  have hdiff : mom A B t - mom A B s = (t - s) * ∑ ω, B ω := by
    simp only [mom, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hBA : ∑ ω, B ω ≤ lam * mom A B s := by
    rw [mom, mul_sum]
    exact sum_le_sum fun ω _ => by
      nlinarith [hodds ω, mul_nonneg (mul_nonneg hl (hB ω)) hs]
  have hup : mom A B t ≤ mom A B s * (1 + lam * (t - s)) := by
    nlinarith [mul_le_mul_of_nonneg_left hBA (sub_nonneg.mpr hst)]
  have hpos : 0 < 1 + lam * (t - s) := by linarith
  have hMt : 0 < mom A B t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sum_nonneg fun ω (_ : ω ∈ univ) => hB ω)]
  have := log_le_log hMt hup
  rw [log_mul hM.ne' hpos.ne'] at this
  have := log_le_sub_one_of_pos hpos
  linarith

/-- Concavity of `x ↦ x ^ α` above one: `Y ^ α - z ^ α ≤ α (Y - z)`. -/
lemma rpow_sub_rpow_le {α z Y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : 1 ≤ z)
    (hzY : z ≤ Y) : Y ^ α - z ^ α ≤ α * (Y - z) := by
  have hz0 : 0 < z := one_pos.trans_le hz
  have hs : -1 ≤ Y / z - 1 := by
    have : 0 ≤ Y / z := div_nonneg (hz0.le.trans hzY) hz0.le
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hα0 hα1
  have hY : Y = z * (1 + (Y / z - 1)) := by field_simp; ring
  have hza : z ^ α ≤ z := by
    simpa using rpow_le_rpow_of_exponent_le hz hα1
  have hq : 0 ≤ Y / z - 1 := by
    rw [sub_nonneg, le_div_iff₀ hz0]; linarith
  have hza0 : 0 ≤ z ^ α := rpow_nonneg hz0.le α
  have e : Y ^ α = z ^ α * (1 + (Y / z - 1)) ^ α := by
    conv_lhs => rw [hY]
    exact mul_rpow hz0.le (by linarith)
  have hzq : z * (Y / z - 1) = Y - z := by field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hb hza0, mul_le_mul_of_nonneg_right hza hq]

/-- Bits §2 with the powered multipliers `s ^ α → t ^ α`, `1 ≤ s ≤ t`:
the extra log moment is at most `α lam (t - s)`. -/
theorem log_mom_incr_rpow_le (hA : ∀ ω, 0 ≤ A ω) (hB : ∀ ω, 0 ≤ B ω)
    (hodds : ∀ ω, B ω ≤ lam * A ω) (hlam : 0 ≤ lam) {α s t : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hs : 1 ≤ s) (hst : s ≤ t) (hM : 0 < mom A B (s ^ α)) :
    log (mom A B (t ^ α)) - log (mom A B (s ^ α)) ≤ α * lam * (t - s) := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hmono : s ^ α ≤ t ^ α := rpow_le_rpow hs0.le hst hα0
  have h := log_mom_incr_le A B lam hA hB hodds (rpow_nonneg hs0.le α) hmono hM
  have := mul_le_mul_of_nonneg_left (rpow_sub_rpow_le hα0 hα1 hs hst) hlam
  nlinarith

end Extend

end PaperB.Ratio

#print axioms PaperB.Ratio.log_moment_le
#print axioms PaperB.Ratio.log_moment_le_odds
#print axioms PaperB.Ratio.gain_ge
#print axioms PaperB.Ratio.total_tmass_bounds
#print axioms PaperB.Ratio.log_total_ratio_le
#print axioms PaperB.Ratio.gain_ge_backgrounds
#print axioms PaperB.Ratio.log_mom_incr_le
#print axioms PaperB.Ratio.log_mom_incr_rpow_le
