module
public import Incoming50

@[expose] public section

/-! A modest list with substantial probability forces a controlled
mean length. Consequently a colour with a small incoming sum and no
blocker has an observable probability after both draws. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Marked44
open Roots50 Usage50 AtomBudget50 Incoming50
namespace LowerU50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x : V} {ℓ K R : ℝ}

lemma mean (hℓ : 10^36 ≤ ℓ) (v : Root G L x) (s : LState G L)
    (hr : 1/ℓ < row R ℓ v s) : Z L (cutoff R ℓ) (G.nb v.1) s v.1 ≤ 2*ℓ^2 := by
  by_contra! hn
  let a := Z L (cutoff R ℓ) (G.nb v.1) s v.1
  have hp : 0 < ℓ := by linarith
  have hi := v.2.2.2.2.1
  have he : row R ℓ v s ≤ exp (-((1/2)^2 * a / 4)) := by
    refine le_trans ?_ (marked_tail L (cutoff R ℓ) hi (g:=v.1) Subset.rfl s
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    exact hit_mono _ (fun t ht => (show ((act L t v.1).card:ℝ) ≤ ℓ^2 from ht).trans
      (by linarith only [hn])) s
  rw [exp_neg,← one_div] at he
  have ha : 2*ℓ^2 < a := hn
  have h1 : ℓ ≤ exp ((1/2)^2 * a/4) := by
    exact le_trans (by linarith only [ha,hp,mul_le_mul_of_nonneg_right hℓ hp.le])
      (Real.add_one_le_exp _)
  exact (not_le.mpr hr) (he.trans (one_div_le_one_div_of_le hp h1))

lemma lower (hℓ : 10^36 ≤ ℓ) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (v : Root G L x) (s : LState G L) (i : C)
    (hb : ¬blocked R ℓ s i v) (hh : ¬high R ℓ s i v)
    (hr : 1/ℓ < row R ℓ v s) : 1 ≤ ℓ^23 * atom R ℓ v s i := by
  have hl : 0 < ℓ := by linarith
  have hj := (chance hℓ hR hc v s i hb hh).trans
    (JensenU50.lower v.2.2.2.2.1 (v:=v.1) Subset.rfl s (cutoff R ℓ) i)
  have hp : 0 ≤ atom R ℓ v s i := sum_nonneg fun t _ =>
    mul_nonneg ((experiment L (G.nb v.1) (cutoff R ℓ)).nonneg s t) ((Branch50.draw t _).pos i)
  have h : Z L (cutoff R ℓ) (G.nb v.1) s v.1 + 1 ≤ ℓ^3 := by
    have h1 : 1 ≤ ℓ^2 := one_le_pow₀ (by linarith)
    linarith only [mean hℓ v s hr,h1,mul_le_mul_of_nonneg_right hℓ (sq_nonneg ℓ)]
  have h2 := hj.trans (mul_le_mul_of_nonneg_right h hp)
  rw [div_le_iff₀ (by positivity)] at h2
  unfold Roots50.atom
  linarith only [h2]

theorem point (hℓ : 10^36 ≤ ℓ) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (v : Root G L x) (s : LState G L) (i : C) :
    row R ℓ v s ≤ 1/ℓ + ind (high R ℓ s i v) + ind (blocked R ℓ s i v) +
      ℓ^23 * atom R ℓ v s i := by
  have hl : 0 < ℓ := by linarith
  have hp : 0 ≤ atom R ℓ v s i := sum_nonneg fun t _ =>
    mul_nonneg ((experiment L (G.nb v.1) (cutoff R ℓ)).nonneg s t) ((Branch50.draw t _).pos i)
  have hm : row R ℓ v s ≤ 1 := (Copy50.unit (experiment L (G.nb v.1) (cutoff R ℓ))
    (Copy50.indicator (modest ℓ v)) s).2
  have h0 := ind_nonneg (high R ℓ s i v.1)
  have h1 := ind_nonneg (blocked R ℓ s i v.1)
  have h2 : 0 ≤ 1/ℓ := by positivity
  have h3 : 0 ≤ ℓ^23 * atom R ℓ v s i := by positivity
  by_cases hb : blocked R ℓ s i v
  · rw [ind_pos hb]
    linarith only [hm,h0,h2,h3]
  by_cases hh : high R ℓ s i v
  · rw [ind_pos hh]
    linarith only [hm,h1,h2,h3]
  rcases le_or_gt (row R ℓ v s) (1/ℓ) with he|he
  · linarith only [he,h0,h1,h3]
  linarith only [lower hℓ hR hc v s i hb hh he,hm,h0,h1,h2]

end LowerU50
#print axioms LowerU50.mean
#print axioms LowerU50.point
