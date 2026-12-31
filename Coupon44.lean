module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset BigOperators

namespace Coupon44

variable {N : Type*} [DecidableEq N]

/-- Product superadditivity: `∏ (f+d) ≥ ∏ f + Σ_h d_h ∏_{A∖h} f` for `f, d ≥ 0`. -/
lemma prod_add_ge (A : Finset N) (f d : N → ℝ) (hf : ∀ h, 0 ≤ f h) (hd : ∀ h, 0 ≤ d h) :
    ∏ h ∈ A, f h + ∑ h ∈ A, d h * ∏ g ∈ A.erase h, f g ≤ ∏ h ∈ A, (f h + d h) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have hmono : ∏ h ∈ A, f h ≤ ∏ h ∈ A, (f h + d h) := by
      clear ih ha
      induction A using Finset.induction_on with
      | empty => simp
      | insert b B hb ihB =>
        rw [prod_insert hb, prod_insert hb]
        exact mul_le_mul (by linarith [hd b]) ihB (prod_nonneg (fun g _ => hf g))
          (by linarith [hf b, hd b])
    have hs : ∑ h ∈ A, d h * ∏ g ∈ (insert a A).erase h, f g
        = f a * ∑ h ∈ A, d h * ∏ g ∈ A.erase h, f g := by
      rw [mul_sum]
      refine sum_congr rfl (fun h hh => ?_)
      have hne : a ≠ h := fun e => ha (e ▸ hh)
      rw [erase_insert_of_ne hne, prod_insert (fun m => ha (mem_of_mem_erase m))]
      ring
    rw [hs]
    have h1 := mul_le_mul_of_nonneg_left ih (hf a)
    have h2 := mul_le_mul_of_nonneg_left hmono (hd a)
    nlinarith [h1, h2]

/-- Removing at most one element: exact expansion of the product. -/
lemma prod_remove_le_one (A B : Finset N) (f : N → ℝ) (hBA : B ⊆ A) (hc : (A \ B).card ≤ 1) :
    ∏ h ∈ B, f h = ∏ h ∈ A, f h + ∑ h ∈ A \ B, (1 - f h) * ∏ g ∈ A.erase h, f g := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · have : A \ B = ∅ := card_eq_zero.mp h0
    have hAB : A = B := le_antisymm (sdiff_eq_empty_iff_subset.mp this) hBA
    subst hAB; simp
  · obtain ⟨a, ha⟩ := card_eq_one.mp h1
    have haA : a ∈ A := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).1
    have hB : B = A.erase a := by
      ext x; constructor
      · intro hx; refine mem_erase.mpr ⟨fun e => ?_, hBA hx⟩
        have : a ∈ A \ B := ha ▸ mem_singleton_self a
        exact (mem_sdiff.mp this).2 (e ▸ hx)
      · intro hx
        obtain ⟨hxa, hxA⟩ := mem_erase.mp hx
        by_contra hxB
        have : x ∈ A \ B := mem_sdiff.mpr ⟨hxA, hxB⟩
        rw [ha] at this; exact hxa (mem_singleton.mp this)
    rw [ha, sum_singleton, hB, ← mul_prod_erase A f haA]
    ring

/-! ## The adaptive experiment

States `σ` (finite), absent-name set `absent s`, transition kernel `K n s s'` at time `n`.
Each step removes at most one absent name and never adds one; the chance that name `h`
is removed at step `n` is at most `u n h`, whatever the current state. -/

variable {σ : Type*} [Fintype σ]

structure Experiment (N σ : Type*) [DecidableEq N] [Fintype σ] where
  absent : σ → Finset N
  K : ℕ → σ → σ → ℝ
  u : ℕ → N → ℝ
  K_nonneg : ∀ n s s', 0 ≤ K n s s'
  K_sum : ∀ n s, ∑ s', K n s s' = 1
  sub : ∀ n s s', 0 < K n s s' → absent s' ⊆ absent s
  one : ∀ n s s', 0 < K n s s' → (absent s \ absent s').card ≤ 1
  hit : ∀ n s h, h ∈ absent s → ∑ s', (if h ∉ absent s' then K n s s' else 0) ≤ u n h

variable (E : Experiment N σ) (q : N → ℝ)

/-- Expected value of `∏_{h absent at the end} q h` after `k` steps starting at time `n`
(finite backward expectation). With `q h = exp (-t_i)` this is `E exp(-∑ t_i Z_i)`. -/
def V : ℕ → ℕ → σ → ℝ
  | 0, _, s => ∏ h ∈ E.absent s, q h
  | k + 1, n, s => ∑ s', E.K n s s' * V k (n + 1) s'

/-- Per-name factor using the draws at times `n, …, n+k-1`:
`F_{n} = F_{n+1} + u_n (1 - F_{n+1})`, `F` at the end is `q`. -/
def F : ℕ → ℕ → N → ℝ
  | 0, _, h => q h
  | k + 1, n, h => F k (n + 1) h + E.u n h * (1 - F k (n + 1) h)

/-- Explicit form: `F = 1 - (1 - q) ∏_j (1 - u_j)`. -/
lemma F_explicit (k n : ℕ) (h : N) :
    F E q k n h = 1 - (1 - q h) * ∏ j ∈ range k, (1 - E.u (n + j) h) := by
  induction k generalizing n with
  | zero => simp [F]
  | succ k ih =>
    rw [F, ih, prod_range_succ']
    simp only [add_zero]
    have : ∀ j, n + 1 + j = n + (j + 1) := fun j => by ring
    simp only [this]
    ring

lemma F_bounds (hq0 : ∀ h, 0 ≤ q h) (hq1 : ∀ h, q h ≤ 1)
    (hu0 : ∀ n h, 0 ≤ E.u n h) (hu1 : ∀ n h, E.u n h ≤ 1) :
    ∀ k n h, 0 ≤ F E q k n h ∧ F E q k n h ≤ 1 := by
  intro k
  induction k with
  | zero => intro n h; exact ⟨hq0 h, hq1 h⟩
  | succ k ih =>
    intro n h
    obtain ⟨a, b⟩ := ih (n + 1) h
    have := hu0 n h; have := hu1 n h
    simp only [F]
    constructor <;> nlinarith

/-- Conditional step: one transition against product test functions. -/
lemma step (n : ℕ) (s : σ) (f : N → ℝ) (hf0 : ∀ h, 0 ≤ f h) (hf1 : ∀ h, f h ≤ 1)
    (hu0 : ∀ h, 0 ≤ E.u n h) :
    ∑ s', E.K n s s' * ∏ h ∈ E.absent s', f h
      ≤ ∏ h ∈ E.absent s, (f h + E.u n h * (1 - f h)) := by
  set A := E.absent s
  have hexp : ∀ s', E.K n s s' * ∏ h ∈ E.absent s', f h
      = E.K n s s' * ∏ h ∈ A, f h
        + ∑ h ∈ A, (if h ∉ E.absent s' then E.K n s s' else 0)
            * ((1 - f h) * ∏ g ∈ A.erase h, f g) := by
    intro s'
    rcases (E.K_nonneg n s s').lt_or_eq with hp | hz
    · rw [prod_remove_le_one A _ f (E.sub n s s' hp) (E.one n s s' hp), mul_add, mul_sum]
      congr 1
      have hfil : (A \ E.absent s') = A.filter (fun h => h ∉ E.absent s') := by
        ext x; simp [mem_sdiff]
      rw [hfil, sum_filter]
      refine sum_congr rfl (fun h _ => ?_)
      split_ifs <;> simp
    · rw [← hz]; simp
  rw [sum_congr rfl (fun s' _ => hexp s'), sum_add_distrib, ← sum_mul, E.K_sum, one_mul,
    sum_comm]
  simp_rw [← sum_mul]
  have hle : ∑ h ∈ A, (∑ s', (if h ∉ E.absent s' then E.K n s s' else 0))
        * ((1 - f h) * ∏ g ∈ A.erase h, f g)
      ≤ ∑ h ∈ A, E.u n h * (1 - f h) * ∏ g ∈ A.erase h, f g := by
    refine sum_le_sum (fun h hh => ?_)
    have hc : 0 ≤ (1 - f h) * ∏ g ∈ A.erase h, f g :=
      mul_nonneg (by linarith [hf1 h]) (prod_nonneg (fun g _ => hf0 g))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (E.hit n s h hh) hc
  have := prod_add_ge A f (fun h => E.u n h * (1 - f h)) hf0
    (fun h => mul_nonneg (hu0 h) (by linarith [hf1 h]))
  linarith

/-- Backward induction: the adaptive coupon inequality (7), from any initial state. -/
theorem adaptive_coupon (hq0 : ∀ h, 0 ≤ q h) (hq1 : ∀ h, q h ≤ 1)
    (hu0 : ∀ n h, 0 ≤ E.u n h) (hu1 : ∀ n h, E.u n h ≤ 1) :
    ∀ k n s, V E q k n s ≤ ∏ h ∈ E.absent s, F E q k n h := by
  intro k
  induction k with
  | zero => intro n s; simp [V, F]
  | succ k ih =>
    intro n s
    have hb := F_bounds E q hq0 hq1 hu0 hu1 k (n + 1)
    calc V E q (k + 1) n s = ∑ s', E.K n s s' * V E q k (n + 1) s' := rfl
      _ ≤ ∑ s', E.K n s s' * ∏ h ∈ E.absent s', F E q k (n + 1) h :=
          sum_le_sum (fun s' _ => mul_le_mul_of_nonneg_left (ih (n + 1) s') (E.K_nonneg n s s'))
      _ ≤ ∏ h ∈ E.absent s, (F E q k (n + 1) h + E.u n h * (1 - F E q k (n + 1) h)) :=
          step E n s _ (fun h => (hb h).1) (fun h => (hb h).2) (hu0 n)
      _ = ∏ h ∈ E.absent s, F E q (k + 1) n h := rfl

/-- Explicit product form of (7). -/
theorem adaptive_coupon_explicit (hq0 : ∀ h, 0 ≤ q h) (hq1 : ∀ h, q h ≤ 1)
    (hu0 : ∀ n h, 0 ≤ E.u n h) (hu1 : ∀ n h, E.u n h ≤ 1) (k n : ℕ) (s : σ) :
    V E q k n s ≤ ∏ h ∈ E.absent s,
      (1 - (1 - q h) * ∏ j ∈ range k, (1 - E.u (n + j) h)) := by
  have := adaptive_coupon E q hq0 hq1 hu0 hu1 k n s
  simpa only [F_explicit] using this

end Coupon44

#print axioms Coupon44.adaptive_coupon
#print axioms Coupon44.adaptive_coupon_explicit
