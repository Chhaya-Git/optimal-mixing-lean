module
public import Green44
public import OneSite44

@[expose] public section

/-! # Rare44: the short-list hypothesis of `OneSite44` from rare-event estimates

Ordinary case (`F = 1`) of `Sweep.tex`, `Levels.tex`, `Weights.tex`, on a finite state
space `Ω` with the uniform (counting) measure.

* `Experiment`      : a doubly stochastic kernel on `Ω`, so it preserves the uniform law.
* `rare_count`      : an event hit with conditional probability `≤ p` from every start has
                      mass `≤ p |Ω|`.
* `weighted_rare`   : the distant-centre argument of `Weights.tex`.  If on `J` the weighted
                      events majorise `θ`, each experiment ends in its event with probability
                      `≤ p_k`, and the end weight is `≤ K` times the start weight whenever the
                      end state lies in `J`, then `θ |J| ≤ K ∑_k l_k p_k ∑_ω m_k(ω)`.
* `centre_rare`     : `|J| ≤ 2 K p Λ |Ω|` with `Λ ≥ max_z ∑_a l_{za}` and rows `∑_z m_z ≤ 1`.
* `majorised_rare`  : unweighted version, for `(eq:terminal)`.
* `maj_of_centre`, `maj_of_green` : `(eq:weightedtest)` pointwise, from `(eq:centre)` and
                      `(eq:mass)`, the latter via `Green44.mass_bound_normalized`.
* `green_rare`      : `centre_rare` with weights `m_z = Z_{xz}/∑_y Z_{xy}` and the
                      majorisation discharged by `maj_of_green`.
* `OrdinaryTest`, `OrdinaryTest.quarter` : badness ⊆ empirical failure ∪ terminal ∪ `J`
                      gives proportion `≤ 1/4`.
* `short_of_hasTest`, `cond_of_tests`, `colouring_of_tests` : instantiation on the fibre
                      `Ω = ↥(banned W x i S)` of `OneSite44`, empty fibres handled directly.
-/

noncomputable section
open scoped Classical
open Finset

namespace Rare44

/-- Real indicator. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases h : p
  · rw [ind_pos h]; norm_num
  · rw [ind_neg h]

section Abstract
variable {Ω : Type*} [Fintype Ω]

/-- Unnormalised uniform mass of an event: its number of states. -/
def mass (E : Ω → Prop) : ℝ := ∑ ω, ind (E ω)

lemma mass_eq_card (E : Ω → Prop) : mass E = ((univ.filter E).card : ℝ) := by
  rw [mass, card_filter]
  push_cast
  rfl

lemma mass_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : mass A ≤ mass B := by
  refine sum_le_sum fun ω _ => ?_
  by_cases hA : A ω
  · rw [ind_pos hA, ind_pos (h ω hA)]
  · rw [ind_neg hA]; exact ind_nonneg _

/-- A finite experiment: transition probabilities with rows and columns summing to one.
Column sums one means that the uniform law is preserved. -/
structure Experiment (Ω : Type*) [Fintype Ω] where
  P : Ω → Ω → ℝ
  nonneg : ∀ ω ω', 0 ≤ P ω ω'
  stochastic : ∀ ω, ∑ ω', P ω ω' = 1
  stationary : ∀ ω', ∑ ω, P ω ω' = 1

/-- Conditional probability, from the start `ω`, of ending in `E`. -/
def Experiment.hit (X : Experiment Ω) (E : Ω → Prop) (ω : Ω) : ℝ :=
  ∑ ω', X.P ω ω' * ind (E ω')

/-- Stationarity of the uniform law: running the experiment does not change sums. -/
lemma Experiment.sum_eq (X : Experiment Ω) (f : Ω → ℝ) :
    ∑ ω', f ω' = ∑ ω, ∑ ω', X.P ω ω' * f ω' := by
  rw [sum_comm]
  refine sum_congr rfl fun ω' _ => ?_
  rw [← sum_mul, X.stationary, one_mul]

/-- A single rare event: conditional probability `≤ p` from every start gives mass `≤ p |Ω|`. -/
theorem rare_count (X : Experiment Ω) (E : Ω → Prop) (p : ℝ) (hp : ∀ ω, X.hit E ω ≤ p) :
    mass E ≤ p * Fintype.card Ω := by
  rw [mass, X.sum_eq]
  calc ∑ ω, ∑ ω', X.P ω ω' * ind (E ω') ≤ ∑ _ω : Ω, p := sum_le_sum fun ω _ => hp ω
    _ = p * Fintype.card Ω := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The distant-centre estimate of `Weights.tex` for `F = 1`, in general weighted form. -/
theorem weighted_rare {ι : Type*} [Fintype ι] (J : Ω → Prop)
    (l : ι → ℝ) (hl : ∀ k, 0 ≤ l k) (E : ι → Ω → Prop)
    (m : ι → Ω → ℝ) (hm : ∀ k ω, 0 ≤ m k ω)
    (X : ι → Experiment Ω) (p : ι → ℝ) (hp : ∀ k ω, (X k).hit (E k) ω ≤ p k)
    (K : ℝ) (hK : 0 ≤ K)
    (hcomp : ∀ k ω ω', 0 < (X k).P ω ω' → J ω' → m k ω' ≤ K * m k ω)
    (θ : ℝ) (hmaj : ∀ ω, J ω → θ ≤ ∑ k, l k * m k ω * ind (E k ω)) :
    θ * mass J ≤ K * ∑ k, l k * p k * ∑ ω, m k ω := by
  have term : ∀ k, ∑ ω, ind (J ω) * m k ω * ind (E k ω) ≤ K * p k * ∑ ω, m k ω := by
    intro k
    rw [(X k).sum_eq]
    calc ∑ ω, ∑ ω', (X k).P ω ω' * (ind (J ω') * m k ω' * ind (E k ω'))
        ≤ ∑ ω, ∑ ω', (X k).P ω ω' * (K * m k ω * ind (E k ω')) := by
          refine sum_le_sum fun ω _ => sum_le_sum fun ω' _ => ?_
          rcases ((X k).nonneg ω ω').eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            by_cases hJ : J ω'
            · rw [ind_pos hJ, one_mul]
              exact mul_le_mul_of_nonneg_right (hcomp k ω ω' hpos hJ) (ind_nonneg _)
            · rw [ind_neg hJ, zero_mul, zero_mul]
              exact mul_nonneg (mul_nonneg hK (hm k ω)) (ind_nonneg _)
      _ = ∑ ω, K * m k ω * (X k).hit (E k) ω := by
          refine sum_congr rfl fun ω _ => ?_
          rw [Experiment.hit, mul_sum]
          exact sum_congr rfl fun ω' _ => by ring
      _ ≤ ∑ ω, K * m k ω * p k :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hp k ω) (mul_nonneg hK (hm k ω))
      _ = K * p k * ∑ ω, m k ω := by
          rw [mul_sum]
          exact sum_congr rfl fun ω _ => by ring
  calc θ * mass J = ∑ ω, ind (J ω) * θ := by
        rw [mass, mul_sum]
        exact sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ ω, ind (J ω) * ∑ k, l k * m k ω * ind (E k ω) := by
        refine sum_le_sum fun ω _ => ?_
        by_cases hJ : J ω
        · rw [ind_pos hJ, one_mul, one_mul]; exact hmaj ω hJ
        · rw [ind_neg hJ, zero_mul, zero_mul]
    _ = ∑ k, l k * ∑ ω, ind (J ω) * m k ω * ind (E k ω) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ k, l k * (K * p k * ∑ ω, m k ω) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (term k) (hl k)
    _ = K * ∑ k, l k * p k * ∑ ω, m k ω := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring

/-- Centres `z` with events `a`: under `J` the weighted test majorises `1/2`, so
`|J| ≤ 2 K p Λ |Ω|` where `Λ` bounds every `∑_a l_{za}`. -/
theorem centre_rare {Z α : Type*} [Fintype Z] [Fintype α] (J : Ω → Prop)
    (l : Z → α → ℝ) (hl : ∀ z a, 0 ≤ l z a) (E : Z → α → Ω → Prop)
    (m : Z → Ω → ℝ) (hm : ∀ z ω, 0 ≤ m z ω) (hrow : ∀ ω, ∑ z, m z ω ≤ 1)
    (X : Z → α → Experiment Ω) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ z a ω, (X z a).hit (E z a) ω ≤ p)
    (K : ℝ) (hK : 0 ≤ K)
    (hcomp : ∀ z a ω ω', 0 < (X z a).P ω ω' → J ω' → m z ω' ≤ K * m z ω)
    (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ : ∀ z, ∑ a, l z a ≤ Λ)
    (hmaj : ∀ ω, J ω → 1/2 ≤ ∑ z, ∑ a, l z a * m z ω * ind (E z a ω)) :
    mass J ≤ 2 * K * p * Λ * Fintype.card Ω := by
  have h : 1/2 * mass J ≤ K * ∑ z, ∑ a, l z a * p * ∑ ω, m z ω := by
    have := weighted_rare (ι := Z × α) J (fun k => l k.1 k.2) (fun k => hl k.1 k.2)
      (fun k => E k.1 k.2) (fun k => m k.1) (fun k => hm k.1) (fun k => X k.1 k.2)
      (fun _ => p) (fun k => hp k.1 k.2) K hK (fun k => hcomp k.1 k.2) (1/2)
      (fun ω hJ => by rw [Fintype.sum_prod_type]; exact hmaj ω hJ)
    rwa [Fintype.sum_prod_type] at this
  have hsum : ∑ z, ∑ a, l z a * p * ∑ ω, m z ω ≤ p * Λ * Fintype.card Ω := by
    calc ∑ z, ∑ a, l z a * p * ∑ ω, m z ω = ∑ z, (∑ a, l z a) * (p * ∑ ω, m z ω) := by
          refine sum_congr rfl fun z _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun a _ => by ring
      _ ≤ ∑ z, Λ * (p * ∑ ω, m z ω) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hΛ z)
            (mul_nonneg hp0 (sum_nonneg fun ω _ => hm z ω))
      _ = p * Λ * ∑ z, ∑ ω, m z ω := by
          rw [mul_sum]
          exact sum_congr rfl fun z _ => by ring
      _ = p * Λ * ∑ ω, ∑ z, m z ω := by rw [sum_comm]
      _ ≤ p * Λ * ∑ _ω : Ω, (1:ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => hrow ω) (mul_nonneg hp0 hΛ0)
      _ = p * Λ * Fintype.card Ω := by simp
  have := mul_le_mul_of_nonneg_left hsum hK
  linarith

/-- Unweighted version, e.g. for `(eq:terminal)`: if `T` is covered by rare events with
coefficients `c_k`, then `|T| ≤ (∑_k c_k p_k) |Ω|`. -/
theorem majorised_rare {ι : Type*} [Fintype ι] (T : Ω → Prop)
    (c : ι → ℝ) (hc : ∀ k, 0 ≤ c k) (E : ι → Ω → Prop)
    (X : ι → Experiment Ω) (p : ι → ℝ) (hp : ∀ k ω, (X k).hit (E k) ω ≤ p k)
    (hmaj : ∀ ω, T ω → 1 ≤ ∑ k, c k * ind (E k ω)) :
    mass T ≤ (∑ k, c k * p k) * Fintype.card Ω := by
  have h := weighted_rare T c hc E (fun _ _ => 1) (fun _ _ => zero_le_one) X p hp 1
    zero_le_one (fun _ _ _ _ _ => le_of_eq (one_mul 1).symm) 1
    (fun ω hT => by simpa using hmaj ω hT)
  have e : ∑ k, c k * p k * ∑ _ω : Ω, (1:ℝ) = (∑ k, c k * p k) * Fintype.card Ω := by
    rw [sum_mul]; simp
  rw [one_mul, one_mul, e] at h
  exact h

/-- Union bound: badness implies empirical failure, a terminal event or `J`. -/
theorem quarter_of_cover (Bad Emp Term J : Ω → Prop)
    (hcover : ∀ ω, Bad ω → Emp ω ∨ Term ω ∨ J ω) (e t j : ℝ)
    (he : mass Emp ≤ e * Fintype.card Ω) (ht : mass Term ≤ t * Fintype.card Ω)
    (hj : mass J ≤ j * Fintype.card Ω) (harith : e + t + j ≤ 1/4) :
    4 * mass Bad ≤ Fintype.card Ω := by
  have hB : mass Bad ≤ mass Emp + mass Term + mass J := by
    rw [mass, mass, mass, mass, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have h1 := ind_nonneg (Emp ω)
    have h2 := ind_nonneg (Term ω)
    have h3 := ind_nonneg (J ω)
    by_cases hb : Bad ω
    · rw [ind_pos hb]
      rcases hcover ω hb with h | h | h
      · rw [ind_pos h]; linarith
      · rw [ind_pos h]; linarith
      · rw [ind_pos h]; linarith
    · rw [ind_neg hb]; linarith
  have hc : (0:ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right harith hc
  linarith

end Abstract

/-! ### The ordinary test as a reusable package -/

/-- Data of the ordinary-case test for a badness event on a finite uniform space.
`emp` is the empirical estimate (Lemma `emp`), `terminal` is `(eq:terminal)` with its own
experiments, and the centre fields are `(eq:weightedtest)` with the experiments of the
distant centres, `(eq:rare)` as `hit`, and the weight comparison of `Weights.tex` as
`compare`.  No field mentions `Bad` except `cover`. -/
structure OrdinaryTest (Ω : Type*) [Fintype Ω] (Bad : Ω → Prop)
    (ιT Z α : Type*) [Fintype ιT] [Fintype Z] [Fintype α] where
  Emp : Ω → Prop
  Term : Ω → Prop
  J : Ω → Prop
  cover : ∀ ω, Bad ω → Emp ω ∨ Term ω ∨ J ω
  e : ℝ
  emp : mass Emp ≤ e * Fintype.card Ω
  c : ιT → ℝ
  c_nonneg : ∀ k, 0 ≤ c k
  ET : ιT → Ω → Prop
  XT : ιT → Experiment Ω
  pT : ιT → ℝ
  hitT : ∀ k ω, (XT k).hit (ET k) ω ≤ pT k
  terminal : ∀ ω, Term ω → 1 ≤ ∑ k, c k * ind (ET k ω)
  l : Z → α → ℝ
  l_nonneg : ∀ z a, 0 ≤ l z a
  E : Z → α → Ω → Prop
  m : Z → Ω → ℝ
  m_nonneg : ∀ z ω, 0 ≤ m z ω
  m_row : ∀ ω, ∑ z, m z ω ≤ 1
  X : Z → α → Experiment Ω
  p : ℝ
  p_nonneg : 0 ≤ p
  hit : ∀ z a ω, (X z a).hit (E z a) ω ≤ p
  K : ℝ
  K_nonneg : 0 ≤ K
  compare : ∀ z a ω ω', 0 < (X z a).P ω ω' → J ω' → m z ω' ≤ K * m z ω
  Λ : ℝ
  Λ_nonneg : 0 ≤ Λ
  Λ_bound : ∀ z, ∑ a, l z a ≤ Λ
  weighted : ∀ ω, J ω → 1/2 ≤ ∑ z, ∑ a, l z a * m z ω * ind (E z a ω)
  arith : e + ∑ k, c k * pT k + 2 * K * p * Λ ≤ 1/4

/-- The ordinary test gives proportion at most `1/4`. -/
theorem OrdinaryTest.quarter {Ω : Type*} [Fintype Ω] {Bad : Ω → Prop}
    {ιT Z α : Type*} [Fintype ιT] [Fintype Z] [Fintype α]
    (T : OrdinaryTest Ω Bad ιT Z α) : 4 * mass Bad ≤ Fintype.card Ω :=
  quarter_of_cover Bad T.Emp T.Term T.J T.cover T.e _ _ T.emp
    (majorised_rare T.Term T.c T.c_nonneg T.ET T.XT T.pT T.hitT T.terminal)
    (centre_rare T.J T.l T.l_nonneg T.E T.m T.m_nonneg T.m_row T.X T.p T.p_nonneg T.hit
      T.K T.K_nonneg T.compare T.Λ T.Λ_nonneg T.Λ_bound T.weighted)
    (by linarith [T.arith])

/-- Existence of an ordinary test, with index types in `Type`. -/
def HasTest (Ω : Type*) [Fintype Ω] (Bad : Ω → Prop) : Prop :=
  ∃ (ιT Z α : Type) (_ : Fintype ιT) (_ : Fintype Z) (_ : Fintype α),
    Nonempty (OrdinaryTest Ω Bad ιT Z α)

theorem HasTest.quarter {Ω : Type*} [Fintype Ω] {Bad : Ω → Prop} (h : HasTest Ω Bad) :
    4 * mass Bad ≤ Fintype.card Ω := by
  obtain ⟨_, _, _, _, _, _, ⟨T⟩⟩ := h
  exact T.quarter

/-! ### `(eq:weightedtest)` from `(eq:centre)` and `(eq:mass)` -/

/-- Pointwise: a weighted mass `θ` on the centres `P_0` and the centre bound
`1_{z ∈ P_0} ≤ ∑_a l_{za} 1_{E_{za}}` give the weighted majorisation. -/
theorem maj_of_centre {Z α : Type*} [Fintype Z] [Fintype α] (P0 : Z → Prop)
    (l : Z → α → ℝ) (hl : ∀ z a, 0 ≤ l z a) (E : Z → α → Prop)
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (θ : ℝ)
    (hmass : θ ≤ ∑ z ∈ univ.filter P0, w z)
    (hcentre : ∀ z, P0 z → 1 ≤ ∑ a, l z a * ind (E z a)) :
    θ ≤ ∑ z, ∑ a, l z a * w z * ind (E z a) := by
  calc θ ≤ ∑ z ∈ univ.filter P0, w z := hmass
    _ ≤ ∑ z ∈ univ.filter P0, w z * ∑ a, l z a * ind (E z a) :=
        sum_le_sum fun z hz => le_mul_of_one_le_right (hw z) (hcentre z (mem_filter.mp hz).2)
    _ ≤ ∑ z, w z * ∑ a, l z a * ind (E z a) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ =>
          mul_nonneg (hw z) (sum_nonneg fun a _ => mul_nonneg (hl z a) (ind_nonneg _))
    _ = ∑ z, ∑ a, l z a * w z * ind (E z a) := by
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring

/-- Normalised resolvent rows are probability vectors. -/
theorem row_normalized {V : Type*} [Fintype V] [DecidableEq V] (L R : V → V → ℝ)
    (hR : ∀ u v, 0 ≤ R u v) (hL : ∀ u v, 0 ≤ L u v)
    (hRL : ∀ u v, R u v = (if u = v then 1 else 0) + ∑ w, R u w * L w v) (x : V) :
    (∀ z, 0 ≤ R x z / ∑ y, R x y) ∧ ∑ z, R x z / ∑ y, R x y = 1 := by
  have hpos := Green44.rowsum_pos L R hL hR hRL x
  refine ⟨fun z => div_nonneg (hR x z) hpos.le, ?_⟩
  rw [← sum_div, div_self hpos.ne']

/-- `(eq:weightedtest)` pointwise at one state, with `m_z = Z_{xz}/∑_y Z_{xy}`, from the
hypotheses of `Green44.mass_bound_normalized` with leak `ε ≤ 3/8` and `(eq:centre)`. -/
theorem maj_of_green {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (L R : V → V → ℝ) (hR : ∀ u v, 0 ≤ R u v) (hL : ∀ u v, 0 ≤ L u v)
    (hRL : ∀ u v, R u v = (if u = v then 1 else 0) + ∑ w, R u w * L w v)
    (T P0 : V → Prop) (hPT : ∀ z, P0 z → T z) (ε : ℝ) (hε : ε ≤ 3/8)
    (hleak : ∀ w, ∑ z ∈ univ.filter (fun z => ¬ T z), L w z ≤ ε)
    (hsend : ∀ z, T z → ¬ P0 z → 8 ≤ ∑ y, L z y)
    (x : V) (hx : T x)
    (l : V → α → ℝ) (hl : ∀ z a, 0 ≤ l z a) (E : V → α → Prop)
    (hcentre : ∀ z, P0 z → 1 ≤ ∑ a, l z a * ind (E z a)) :
    1/2 ≤ ∑ z, ∑ a, l z a * (R x z / ∑ y, R x y) * ind (E z a) := by
  have hmass := Green44.mass_bound_normalized L R hR hL hRL T P0 hPT ε hleak hsend x hx
  exact maj_of_centre P0 l hl E (fun z => R x z / ∑ y, R x y)
    (row_normalized L R hR hL hRL x).1 (1/2) (by linarith) hcentre

/-- `centre_rare` with the Green weights: `(eq:weightedtest)` is no longer an input, only
`(eq:mass)`'s hypotheses on `J`, `(eq:centre)`, the experiments and the comparison. -/
theorem green_rare {Ω : Type*} [Fintype Ω] {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] (J : Ω → Prop) (x : V)
    (L R : Ω → V → V → ℝ) (T P0 : Ω → V → Prop) (ε : ℝ) (hε : ε ≤ 3/8)
    (hR : ∀ ω, J ω → ∀ u v, 0 ≤ R ω u v) (hL : ∀ ω, J ω → ∀ u v, 0 ≤ L ω u v)
    (hRL : ∀ ω, J ω → ∀ u v, R ω u v = (if u = v then 1 else 0) + ∑ w, R ω u w * L ω w v)
    (hPT : ∀ ω, J ω → ∀ z, P0 ω z → T ω z)
    (hleak : ∀ ω, J ω → ∀ w, ∑ z ∈ univ.filter (fun z => ¬ T ω z), L ω w z ≤ ε)
    (hsend : ∀ ω, J ω → ∀ z, T ω z → ¬ P0 ω z → 8 ≤ ∑ y, L ω z y)
    (hx : ∀ ω, J ω → T ω x)
    (m : V → Ω → ℝ) (hm : ∀ z ω, 0 ≤ m z ω) (hrow : ∀ ω, ∑ z, m z ω ≤ 1)
    (hmJ : ∀ ω, J ω → ∀ z, m z ω = R ω x z / ∑ y, R ω x y)
    (l : V → α → ℝ) (hl : ∀ z a, 0 ≤ l z a) (E : V → α → Ω → Prop)
    (hcentre : ∀ ω, J ω → ∀ z, P0 ω z → 1 ≤ ∑ a, l z a * ind (E z a ω))
    (X : V → α → Experiment Ω) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ z a ω, (X z a).hit (E z a) ω ≤ p)
    (K : ℝ) (hK : 0 ≤ K)
    (hcomp : ∀ z a ω ω', 0 < (X z a).P ω ω' → J ω' → m z ω' ≤ K * m z ω)
    (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ : ∀ z, ∑ a, l z a ≤ Λ) :
    mass J ≤ 2 * K * p * Λ * Fintype.card Ω := by
  refine centre_rare J l hl E m hm hrow X p hp0 hp K hK hcomp Λ hΛ0 hΛ fun ω hJ => ?_
  have h := maj_of_green (L ω) (R ω) (hR ω hJ) (hL ω hJ) (hRL ω hJ) (T ω) (P0 ω)
    (hPT ω hJ) ε hε (hleak ω hJ) (hsend ω hJ) x (hx ω hJ) l hl (fun z a => E z a ω)
    (hcentre ω hJ)
  simp_rw [hmJ ω hJ]
  exact h

end Rare44

/-! ### Instantiation on the fibres of `OneSite44` -/

namespace PaperB.Network
open Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres Rare44
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]

omit [Fintype V] [Fintype C] in
lemma card_filter_mass {β : Type*} (A : Finset β) (P : β → Prop) [DecidablePred P] :
    ((A.filter P).card : ℝ) = Rare44.mass (fun s : ↥A => P s.1) := by
  rw [card_filter]
  push_cast
  rw [← Finset.sum_coe_sort A, Rare44.mass]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : P s.1
  · rw [ind_pos h]; simp [h]
  · rw [ind_neg h]; simp [h]

/-- The short-list hypothesis at `y` on the fibre `Ω = ↥(banned W x i S)`, from an ordinary
test for any threshold `M ≥ 4` (the paper's `a_y < m`). -/
theorem short_of_hasTest (W : Finset V) (x : V) (i : G.State C) (S : Finset V) (y : V)
    {M : ℕ} (hM : 4 ≤ M)
    (hT : HasTest ↥(G.banned W x i S) (fun s => (G.legal y s.1).card < M)) :
    4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
  have hq := hT.quarter
  have hmono : Rare44.mass (fun s : ↥(G.banned W x i S) => (G.legal y s.1).card < 4) ≤
      Rare44.mass (fun s : ↥(G.banned W x i S) => (G.legal y s.1).card < M) :=
    mass_mono fun s h => lt_of_lt_of_le h hM
  have hc : ((G.shortList y (G.banned W x i S)).card : ℝ) =
      Rare44.mass (fun s : ↥(G.banned W x i S) => (G.legal y s.1).card < 4) := by
    rw [shortList]
    exact card_filter_mass _ _
  have hcard : (Fintype.card ↥(G.banned W x i S) : ℝ) = (G.banned W x i S).card := by
    rw [Fintype.card_coe]
  have : (4:ℝ) * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
    rw [hc, ← hcard]
    linarith
  exact_mod_cast this

/-- Empty fibres need no test. -/
theorem short_of_tests_nonempty (W : Finset V) (x : V) (i : G.State C) (S : Finset V) (y : V)
    {M : ℕ} (hM : 4 ≤ M)
    (hT : (G.banned W x i S).Nonempty →
      HasTest ↥(G.banned W x i S) (fun s => (G.legal y s.1).card < M)) :
    4 * (G.shortList y (G.banned W x i S)).card ≤ (G.banned W x i S).card := by
  rcases (G.banned W x i S).eq_empty_or_nonempty with h | h
  · simp [shortList, h]
  · exact G.short_of_hasTest W x i S y hM (hT h)

/-- The `cond` hypothesis of `colouring` from ordinary tests on the nonempty fibres. -/
theorem cond_of_tests {b : ℝ} {h m J d M : ℕ} (hM : 4 ≤ M) (deg : ∀ x, (G.nb x).card ≤ d)
    (hb : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (tests : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, ∀ y ∈ G.nb x \ W, y ∉ S → (G.banned W x i S).Nonempty →
        HasTest ↥(G.banned W x i S) (fun s => (G.legal y s.1).card < M)) :
    ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      exp (-b) * fibreMass (G.pin (W.erase x)ᶜ) G.uniform (G.pin (W.erase x)ᶜ i) ≤
        fibreMass (G.pin Wᶜ) G.uniform (G.pin Wᶜ i) :=
  G.cond_of_short deg hb fun W hW hs x hx hE i S hS y hy hyS =>
    G.short_of_tests_nonempty W x i S y hM (tests W hW hs x hx hE i S hS y hy hyS)

variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

/-- `colouring` with `cond` discharged by ordinary tests. -/
theorem colouring_of_tests {u b c δ : ℝ} {h m J d M : ℕ} (hM : 4 ≤ M)
    (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (deg : ∀ x, (G.nb x).card ≤ d)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (tests : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, ∀ y ∈ G.nb x \ W, y ∉ S → (G.banned W x i S).Nonempty →
        HasTest ↥(G.banned W x i S) (fun s => (G.legal y s.1).card < M))
    (conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (tst : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∃ w, feasible G.near U m w ∧
        Fibre.lowTest G.uniform (G.siteLaw C u) U (G.pin U) w c δ) :
    let B := Fintype.card V * log (Fintype.card C)
    let L := (B/J+2)*(1+(((↑(d+1 : ℕ) : ℝ)+c)/δ)*J)/c
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C u) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C u x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η) :=
  G.colouring_of_short hq hJ hm hh hb hc hd deg hs hscale hfloor
    (fun W hW hs' x hx hE i S hS y hy hyS =>
      G.short_of_tests_nonempty W x i S y hM (tests W hW hs' x hx hE i S hS y hy hyS))
    conn tst

end PaperB.Network

#print axioms Rare44.rare_count
#print axioms Rare44.weighted_rare
#print axioms Rare44.centre_rare
#print axioms Rare44.majorised_rare
#print axioms Rare44.quarter_of_cover
#print axioms Rare44.OrdinaryTest.quarter
#print axioms Rare44.maj_of_centre
#print axioms Rare44.maj_of_green
#print axioms Rare44.green_rare
#print axioms PaperB.Network.short_of_hasTest
#print axioms PaperB.Network.short_of_tests_nonempty
#print axioms PaperB.Network.cond_of_tests
#print axioms PaperB.Network.colouring_of_tests
