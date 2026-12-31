module
public import Mathlib

@[expose] public section

/-!
# Vacancy44: the subset-sum estimate behind HardNew.md §2, (4)

Deterministic part of the product-space inequality
`q_* |g(0) - E g|^2 ≤ C/(1+K) Σ_C E Var_C(g)` in HardNew.md §2.

Components are indexed by an arbitrary finite type `ι`, with weights `k i ∈ [0,1]`,
`K = Σ k i` and `q_* = Π (1 + k i)⁻¹`.

* `subset_sum_bound`: `q_* Σ_{S ≠ ∅} (Π_{i∈S} k i)/|S| ≤ 4/(1+K)`.
  Proved without integration: with `A` the unnormalised subset sum and
  `P = Π (1 + k i) = Σ_S Π_{i∈S} k i`, split `K·A = Σ_S Σ_i k_i w(S)/|S|` by `i ∈ S`
  (at most `P`, as `k_i ≤ 1`) and `i ∉ S` (reindexed by `T = insert i S`; each `T`
  then costs `|T|/(|T|-1) ≤ 2`, so at most `2P`). With `A ≤ P` this gives
  `(1+K) A ≤ 4P`.
* `cauchy_combination`: if `‖g_S(0)‖² ≤ v_S Π_{i∈S} k i` for nonempty `S`, then
  `q_* ‖Σ_{S≠∅} g_S(0)‖² ≤ 4/(1+K) Σ_S |S| v_S`.

The ANOVA decomposition itself (which supplies `v_S = ‖g_S‖²` and the evaluation
bound) is not formalised here.
-/

open Finset

namespace Vacancy44

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of a set of components, `Π_{i∈S} k i`. -/
noncomputable def w (k : ι → ℝ) (S : Finset ι) : ℝ := ∏ i ∈ S, k i

omit [Fintype ι] [DecidableEq ι] in
lemma w_nonneg {k : ι → ℝ} (hk0 : ∀ i, 0 ≤ k i) (S : Finset ι) : 0 ≤ w k S :=
  prod_nonneg fun i _ => hk0 i

/-- `Π (1 + k i) = Σ_S Π_{i∈S} k i`. -/
lemma sum_w (k : ι → ℝ) : ∑ S : Finset ι, w k S = ∏ i, (1 + k i) := by
  have h := Finset.prod_add k (fun _ => (1 : ℝ)) (univ : Finset ι)
  simp only [prod_const_one, mul_one, powerset_univ] at h
  rw [show (∏ i, (1 + k i)) = ∏ i, (k i + 1) from prod_congr rfl fun i _ => add_comm _ _, h]
  rfl

omit [DecidableEq ι] in
/-- The `i ∈ S` part: at most `Σ_S w(S)`. -/
lemma term_in {k : ι → ℝ} (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ 1) :
    ∑ S : Finset ι, (∑ i ∈ S, k i) * (w k S / S.card) ≤ ∑ S : Finset ι, w k S := by
  apply sum_le_sum
  intro S _
  rcases Nat.eq_zero_or_pos S.card with h | h
  · simp [h, w_nonneg hk0]
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast h
    have hs : ∑ i ∈ S, k i ≤ S.card := by
      calc ∑ i ∈ S, k i ≤ ∑ i ∈ S, (1 : ℝ) := sum_le_sum fun i _ => hk1 i
        _ = S.card := by simp
    rw [mul_div_assoc', div_le_iff₀ hc]
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (w_nonneg hk0 S)]

/-- Reindexing `S ↦ insert i S` for a fixed `i ∉ S`. -/
lemma reindex (k : ι → ℝ) (i : ι) :
    ∑ S ∈ univ.filter (fun S : Finset ι => i ∉ S), k i * (w k S / S.card)
      = ∑ T ∈ univ.filter (fun T : Finset ι => i ∈ T), w k T / ((T.card : ℝ) - 1) := by
  apply sum_nbij' (fun S => insert i S) (fun T => T.erase i)
  · intro S _; simp
  · intro T _; simp
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact erase_insert hS
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    exact insert_erase hT
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    simp only [w, prod_insert hS, card_insert_of_notMem hS]
    push_cast
    rw [add_sub_cancel_right]
    ring

/-- `c/(c-1) ≤ 2` in the form used for each `T` (with Lean's `x/0 = 0` for `c ≤ 1`). -/
lemma card_div_le (c : ℕ) (x : ℝ) (hx : 0 ≤ x) : (c : ℝ) * (x / ((c : ℝ) - 1)) ≤ 2 * x := by
  rcases Nat.lt_or_ge c 2 with h | h
  · interval_cases c <;> simp <;> linarith
  · have hc : (2 : ℝ) ≤ c := by exact_mod_cast h
    have hpos : (0 : ℝ) < (c : ℝ) - 1 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [mul_nonneg hx (sub_nonneg.2 hc)]

/-- The `i ∉ S` part: at most `2 Σ_S w(S)`. -/
lemma term_out {k : ι → ℝ} (hk0 : ∀ i, 0 ≤ k i) :
    ∑ S : Finset ι, (∑ i ∈ Sᶜ, k i) * (w k S / S.card) ≤ 2 * ∑ S : Finset ι, w k S := by
  calc ∑ S : Finset ι, (∑ i ∈ Sᶜ, k i) * (w k S / S.card)
      = ∑ S : Finset ι, ∑ i ∈ Sᶜ, k i * (w k S / S.card) := by simp_rw [sum_mul]
    _ = ∑ i, ∑ S ∈ univ.filter (fun S : Finset ι => i ∉ S), k i * (w k S / S.card) := by
        apply sum_comm'
        intro S i
        simp
    _ = ∑ i, ∑ T ∈ univ.filter (fun T : Finset ι => i ∈ T), w k T / ((T.card : ℝ) - 1) :=
        sum_congr rfl fun i _ => reindex k i
    _ = ∑ T : Finset ι, ∑ i ∈ T, w k T / ((T.card : ℝ) - 1) := by
        apply sum_comm'
        intro i T
        simp
    _ = ∑ T : Finset ι, (T.card : ℝ) * (w k T / ((T.card : ℝ) - 1)) := by
        simp [sum_const, nsmul_eq_mul]
    _ ≤ ∑ T : Finset ι, 2 * w k T :=
        sum_le_sum fun T _ => card_div_le _ _ (w_nonneg hk0 T)
    _ = 2 * ∑ S : Finset ι, w k S := by rw [mul_sum]

/-- Unnormalised form over all `S` (the `S = ∅` term is `0` since `x/0 = 0`):
`(1+K) Σ_S w(S)/|S| ≤ 4 Π (1 + k i)`. -/
lemma one_add_mul_sum_le {k : ι → ℝ} (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ 1) :
    (1 + ∑ i, k i) * ∑ S : Finset ι, w k S / S.card ≤ 4 * ∏ i, (1 + k i) := by
  have hA : ∑ S : Finset ι, w k S / S.card ≤ ∑ S : Finset ι, w k S := by
    apply sum_le_sum
    intro S _
    rcases Nat.eq_zero_or_pos S.card with h | h
    · simp [h, w_nonneg hk0]
    · exact div_le_self (w_nonneg hk0 S) (by exact_mod_cast h)
  have hKA : (∑ i, k i) * ∑ S : Finset ι, w k S / S.card
      = ∑ S : Finset ι, (∑ i ∈ S, k i) * (w k S / S.card)
        + ∑ S : Finset ι, (∑ i ∈ Sᶜ, k i) * (w k S / S.card) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    rw [← add_mul, sum_add_sum_compl]
  have h1 := term_in hk0 hk1
  have h2 := term_out (k := k) hk0
  rw [← sum_w]
  nlinarith

/-- **Subset-sum estimate.** For `k i ∈ [0,1]`, `K = Σ k i`, `q_* = Π (1 + k i)⁻¹`:
`q_* Σ_{S ≠ ∅} (Π_{i∈S} k i)/|S| ≤ 4/(1+K)`. -/
theorem subset_sum_bound (k : ι → ℝ) (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ 1) :
    (∏ i, (1 + k i)⁻¹) *
        ∑ S ∈ univ.filter (fun S : Finset ι => S.Nonempty), (∏ i ∈ S, k i) / S.card
      ≤ 4 / (1 + ∑ i, k i) := by
  have hfilt : ∑ S ∈ univ.filter (fun S : Finset ι => S.Nonempty), (∏ i ∈ S, k i) / S.card
      = ∑ S : Finset ι, w k S / S.card := by
    rw [sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S.Nonempty
    · simp [hS, w]
    · rw [not_nonempty_iff_eq_empty] at hS
      subst hS
      simp
  have hP : 0 < ∏ i, (1 + k i) := prod_pos fun i _ => by linarith [hk0 i]
  have hK : 0 < 1 + ∑ i, k i := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hk0 i]
  rw [hfilt, prod_inv_distrib, inv_mul_eq_div, div_le_div_iff₀ hP hK, mul_comm]
  exact one_add_mul_sum_le hk0 hk1

/-- **Cauchy combination.** If `‖x_S‖² ≤ v_S Π_{i∈S} k i` for every nonempty `S`
(in HardNew.md: `x_S = g_S(0)`, `v_S = ‖g_S‖₂²`), then
`q_* ‖Σ_{S≠∅} x_S‖² ≤ 4/(1+K) · Σ_S |S| v_S`. -/
theorem cauchy_combination {E : Type*} [SeminormedAddCommGroup E]
    (k : ι → ℝ) (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ 1)
    (x : Finset ι → E) (v : Finset ι → ℝ) (hv : ∀ S, 0 ≤ v S)
    (hx : ∀ S : Finset ι, S.Nonempty → ‖x S‖ ^ 2 ≤ v S * ∏ i ∈ S, k i) :
    (∏ i, (1 + k i)⁻¹) * ‖∑ S ∈ univ.filter (fun S : Finset ι => S.Nonempty), x S‖ ^ 2
      ≤ 4 / (1 + ∑ i, k i) * ∑ S : Finset ι, (S.card : ℝ) * v S := by
  set F := univ.filter (fun S : Finset ι => S.Nonempty) with hF
  set f : Finset ι → ℝ := fun S => Real.sqrt ((S.card : ℝ) * v S) with hf
  set g : Finset ι → ℝ := fun S => Real.sqrt ((∏ i ∈ S, k i) / S.card) with hg
  have hprod : ∀ S, 0 ≤ ∏ i ∈ S, k i := fun S => prod_nonneg fun i _ => hk0 i
  have hpt : ∀ S ∈ F, ‖x S‖ ≤ f S * g S := by
    intro S hS
    simp only [hF, mem_filter, mem_univ, true_and] at hS
    have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hfg : f S * g S = Real.sqrt (v S * ∏ i ∈ S, k i) := by
      simp only [hf, hg]
      rw [← Real.sqrt_mul (mul_nonneg hc.le (hv S))]
      congr 1
      field_simp
    rw [hfg]
    exact Real.le_sqrt_of_sq_le (hx S hS)
  have h1 : ‖∑ S ∈ F, x S‖ ≤ ∑ S ∈ F, f S * g S :=
    (norm_sum_le _ _).trans (sum_le_sum hpt)
  have h2 : ‖∑ S ∈ F, x S‖ ^ 2 ≤ (∑ S ∈ F, f S ^ 2) * ∑ S ∈ F, g S ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  have hf2 : ∑ S ∈ F, f S ^ 2 ≤ ∑ S : Finset ι, (S.card : ℝ) * v S := by
    calc ∑ S ∈ F, f S ^ 2 = ∑ S ∈ F, (S.card : ℝ) * v S :=
          sum_congr rfl fun S _ => Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hv S))
      _ ≤ ∑ S : Finset ι, (S.card : ℝ) * v S :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun S _ _ => mul_nonneg (Nat.cast_nonneg _) (hv S)
  have hg2 : ∑ S ∈ F, g S ^ 2 = ∑ S ∈ F, (∏ i ∈ S, k i) / S.card :=
    sum_congr rfl fun S _ => Real.sq_sqrt (div_nonneg (hprod S) (Nat.cast_nonneg _))
  have hq : 0 ≤ ∏ i, (1 + k i)⁻¹ := prod_nonneg fun i _ => inv_nonneg.2 (by linarith [hk0 i])
  have hV : 0 ≤ ∑ S : Finset ι, (S.card : ℝ) * v S :=
    sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hv S)
  have hG : 0 ≤ ∑ S ∈ F, (∏ i ∈ S, k i) / S.card :=
    sum_nonneg fun S _ => div_nonneg (hprod S) (Nat.cast_nonneg _)
  have hsub := subset_sum_bound k hk0 hk1
  rw [← hF] at hsub
  calc (∏ i, (1 + k i)⁻¹) * ‖∑ S ∈ F, x S‖ ^ 2
      ≤ (∏ i, (1 + k i)⁻¹) *
          ((∑ S : Finset ι, (S.card : ℝ) * v S) * ∑ S ∈ F, (∏ i ∈ S, k i) / S.card) := by
        apply mul_le_mul_of_nonneg_left _ hq
        rw [← hg2]
        exact h2.trans (mul_le_mul_of_nonneg_right hf2 (hg2 ▸ hG))
    _ = (∑ S : Finset ι, (S.card : ℝ) * v S) *
          ((∏ i, (1 + k i)⁻¹) * ∑ S ∈ F, (∏ i ∈ S, k i) / S.card) := by ring
    _ ≤ (∑ S : Finset ι, (S.card : ℝ) * v S) * (4 / (1 + ∑ i, k i)) :=
        mul_le_mul_of_nonneg_left hsub hV
    _ = 4 / (1 + ∑ i, k i) * ∑ S : Finset ι, (S.card : ℝ) * v S := by ring

end Vacancy44

#print axioms Vacancy44.subset_sum_bound
#print axioms Vacancy44.cauchy_combination
