module
public import Pairs100
public import Ball94

@[expose] public section

/-! A relative test needs both the observation and its prediction to
agree outside the affected neighbourhood. -/
noncomputable section
open scoped Classical
open Finset
namespace PaperB.Redraw93

variable {V Ω : Type*} [Fintype V] [Fintype Ω]

private lemma sum_change100 (S : Finset V) (f g : V → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (he : ∀ i ∉ S, f i = g i) :
    |(∑ i, f i) - ∑ i, g i| ≤ (S.card:ℝ) := by
  rw [← sum_sub_distrib, ← sum_subset (subset_univ S)
    (fun i _ hi => sub_eq_zero.mpr (he i hi))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ) := by
      refine sum_le_sum fun i _ => abs_le.mpr ?_
      constructor <;> linarith only [hf i,hg i]
    _ = _ := by simp

/-- If at most m centres are affected, the oscillation is at most 2m.
The factor two follows from |a-b|+|a+b| = 2 max(|a|,|b|). -/
theorem osc100 (K : V → Ω → Ω → ℝ) (Y : V → Ω → ℝ)
    (hK : ∀ v s t, 0 ≤ K v s t) (hrow : ∀ v s, ∑ t, K v s t = 1)
    (hY : ∀ v s, 0 ≤ Y v s ∧ Y v s ≤ 1)
    (S : Finset V) (s t : Ω)
    (he : ∀ i ∉ S, Y i s = Y i t ∧
       ∑ u, K i s u * Y i u = ∑ u, K i t u * Y i u) :
    |drift100 K Y s - drift100 K Y t| + |height100 K Y s - height100 K Y t| ≤
       2 * (S.card:ℝ) := by
  have hh (i : V) (a : Ω) :
      0 ≤ ∑ u, K i a u * Y i u ∧ (∑ u, K i a u * Y i u) ≤ 1 := by
    refine ⟨sum_nonneg fun u _ => mul_nonneg (hK i a u) (hY i u).1, ?_⟩
    exact le_trans (sum_le_sum fun u _ => mul_le_of_le_one_right (hK i a u) (hY i u).2)
      (hrow i a).le
  have h₁ : |seen100 Y s - seen100 Y t| ≤ (S.card:ℝ) :=
    sum_change100 S _ _ (fun i => hY i s) (fun i => hY i t) (fun i hi => (he i hi).1)
  have h₂ : |predicted100 K Y s - predicted100 K Y t| ≤ (S.card:ℝ) :=
    sum_change100 S _ _ (fun i => hh i s) (fun i => hh i t) (fun i hi => (he i hi).2)
  rw [abs_le] at h₁ h₂
  unfold drift100 height100
  rw [abs_eq_max_neg,abs_eq_max_neg,max_add,add_max,add_max]
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

/-- Updating neighbours of v may affect predictions through distance two
around any centre. Only the ball of radius three about v needs charging. -/
theorem osc100_near {C : Type*} {G : Network V} {d : ℕ}
    (hr : ∀ i, (G.nb i).card = d) (c : Ω → V → C)
    (K : V → Ω → Ω → ℝ) (Y : V → Ω → ℝ)
    (hK : ∀ v s t, 0 ≤ K v s t) (hrow : ∀ v s, ∑ t, K v s t = 1)
    (hY : ∀ v s, 0 ≤ Y v s ∧ Y v s ≤ 1)
    (ho : ∀ v s t, 0 < K v s t → ∀ y ∉ G.nb v, c s y = c t y)
    (hl : ∀ i s t, (∀ y ∈ near G 2 i, c s y = c t y) →
       Y i s = Y i t ∧ ∑ u, K i s u * Y i u = ∑ u, K i t u * Y i u)
    (v : V) (s t : Ω) (hp : 0 < K v s t) :
    |drift100 K Y s - drift100 K Y t| + |height100 K Y s - height100 K Y t| ≤
       2 * ((d:ℝ)+1)^3 := by
  refine (osc100 K Y hK hrow hY (near G 3 v) s t ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  case refine_2 => exact_mod_cast near_size hr 3 v
  intro i hi
  exact hl i s t fun y hy => ho v s t hp y (fun hn =>
    disjoint_left.mp (far_disjoint (k:=2) hi) hn hy)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.osc100
#print axioms PaperB.Redraw93.osc100_near
