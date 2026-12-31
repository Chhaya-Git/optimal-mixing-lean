module
public import Rates49

@[expose] public section

/-! Compare the singleton redraw variances with the move derivatives.
The marked lists can be shorter by one, including in a neighbour's
redraw. The marked vertex itself is always omitted. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
open Spectral45 Rates49 Redraw48
namespace Derivative49
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ κ : ℝ} {x y : V} {i : ↥(L x)}

def site (u : ℝ) (F : Env G L x i → ℝ) (y : V) :=
  ∑ s, ∑ t ∈ choices y s, rate u y (src s) * (F t - F s)^2

def form (u : ℝ) (f : LState G L → ℝ) (w : V → V → ℝ) :=
  ∑ x, ∑ i : ↥(L x), ∑ y ∈ univ.erase x, w x y *
    site u (field (x:=x) (i:=i) u f) y

lemma var {Ω : Type*} [Fintype Ω] (X : Rare44.Experiment Ω) (F : Ω → ℝ) (s : Ω) :
    ∑ t, X.P s t * (F t - Flags.tot (X.P s) F)^2 ≤
      ∑ t, X.P s t * (F t - F s)^2 := by
  have eq (a : ℝ) : (∑ t, X.P s t * (F t - a)^2) =
      (∑ t, X.P s t * (F t)^2) - 2 * Flags.tot (X.P s) F * a + a^2 := by
    simp_rw [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_assoc,
      mul_right_comm (X.P s _) 2, ← sum_mul, X.stochastic]
    unfold Flags.tot
    ring
  rw [eq, eq]
  linarith only [sq_nonneg (Flags.tot (X.P s) F - F s)]

omit [Fintype C] in
lemma extra (s : Env G L x i) (y : V) :
    ((act L (src s) y).card : ℝ) ≤ (act (mark G L x i) s y).card + (1:ℝ) := by
  have sub : act L (src s) y ⊆ insert i.val (act (mark G L x i) s y) := by
    intro c hc
    by_cases h : c = i.val
    · exact mem_insert.mpr (.inl h)
    obtain ⟨ha,hb⟩ := mem_filter.mp hc
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨?_,hb⟩))
    unfold mark
    split_ifs
    · exact mem_erase.mpr ⟨h,ha⟩
    · exact ha
  exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)

theorem variance (hl : 0 < ℓ) (hκ : 1 ≤ κ) (F : Env G L x i → ℝ) (y : V) :
    condVar (experiment (mark G L x i) {y} (lim ℓ)) F ≤
      100 * κ * site (κ*ℓ) F y := by
  let L' := mark G L x i
  let X := experiment (G:=G) L' {y} (lim ℓ)
  have hk : 0 ≤ κ := by linarith
  rw [condVar, site, mul_sum]
  refine sum_le_sum fun s _ => (var X F s).trans ?_
  rw [mul_sum, choices, sum_filter]
  refine sum_le_sum fun t _ => ?_
  rcases (X.nonneg s t).eq_or_lt with h0|hp
  · rw [← h0, zero_mul]
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (nn _ _ _) (sq_nonneg _))
    · exact le_rfl
  have sup := Telescope49.support (Telescope49.single G y) hp
  have ht : atSite y s t := fun v hv => sup.1 v (by simpa using hv)
  rw [ite_eq_left ht, ← mul_assoc]
  by_cases hs : skip L' (lim ℓ) s y
  · have he := sup.2 y (mem_singleton_self _)
    rw [eff, ite_eq_left hs, mem_singleton] at he
    have e := same_colour ht (show atSite y s s from fun _ _ => rfl) he
    rw [e, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold X
  rw [Split45.P_form L' _ (Telescope49.single G y), Rare44.ind_pos sup,
    prod_singleton, eff, ite_eq_right hs]
  exact Rates49.cap hκ hl (by exact_mod_cast card_pos.mpr ⟨_,mem_act_self L' s y⟩)
    (active.mp (not_lt.mp hs)) (extra s y)

end Derivative49
#print axioms Derivative49.extra
#print axioms Derivative49.variance
