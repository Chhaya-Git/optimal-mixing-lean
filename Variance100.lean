module
public import Pairs100
public import Product48

@[expose] public section

/-! Comparing a reversible partial redraw to a full redraw on its fibre. -/
noncomputable section
open scoped Classical
open Finset Rare44 Redraw48 Independent44
namespace PaperB.Redraw93

variable {Ω : Type*} [Fintype Ω]

/-- The reference value may be chosen independently on each component of
the support of K. -/
theorem edge100_mean (K : Ω → Ω → ℝ) (hK : ∀ s t, 0 ≤ K s t)
    (hrow : ∀ s, ∑ t, K s t = 1) (hsym : ∀ s t, K s t = K t s)
    (m : Ω → ℝ) (hm : ∀ s t, 0 < K s t → m s = m t) (F : Ω → ℝ) :
    edge100 K F ≤ 2 * ∑ s, (F s - m s)^2 := by
  have hcol (t : Ω) : ∑ s, K s t = 1 := by
    rw [← hrow t]; exact sum_congr rfl fun s _ => hsym s t
  calc
    _ ≤ ∑ s, ∑ t, (K s t * (F s - m s)^2 + K s t * (F t - m t)^2) := by
      refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
      rcases (hK s t).eq_or_lt with h|h
      · simp [← h]
      rw [hm s t h]
      linarith only [mul_nonneg h.le (sq_nonneg (F s + F t - 2*m t))]
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, hrow, one_mul]
      rw [sum_comm (f:=fun s t => K s t * (F t - m t)^2)]
      simp only [← sum_mul,hcol,one_mul,two_mul]

private lemma fibre_mean {B : Type*} (l : Ω → B) (F : Ω → ℝ) {s t : Ω}
    (h : l s = l t) :
    Flags.tot ((Fibre44.redraw l).P s) F = Flags.tot ((Fibre44.redraw l).P t) F := by
  unfold Flags.tot
  simp only [Fibre44.redraw_P,Fibre44.size_congr l h,h]

/-- No projection identity is needed for K itself. Its support must
preserve the label of the reference redraw. -/
theorem edge100_fibre {B : Type*} (K : Ω → Ω → ℝ) (hK : ∀ s t, 0 ≤ K s t)
    (hrow : ∀ s, ∑ t, K s t = 1) (hsym : ∀ s t, K s t = K t s)
    (l : Ω → B) (hl : ∀ s t, 0 < K s t → l s = l t) (F : Ω → ℝ) :
    edge100 K F ≤ 2 * condVar (Fibre44.redraw l) F := by
  let m : Ω → ℝ := fun s => Flags.tot ((Fibre44.redraw l).P s) F
  refine (edge100_mean K hK hrow hsym m (fun s t h => fibre_mean l F (hl s t h)) F).trans_eq ?_
  rw [(Fibre44.redraw l).sum_eq (fun s => (F s - m s)^2)]
  apply congrArg (fun r : ℝ => 2 * r)
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  by_cases h : l t = l s
  · exact congrArg (fun r => (Fibre44.redraw l).P s t * (F t - r)^2) (fibre_mean l F h)
  simp only [Fibre44.redraw_P, ind_neg h, zero_div, zero_mul]

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}

/-- A partial update inside an independent set costs at most twice the
sum of the conditional variances at its sites. -/
theorem edge100_indep (K : LState G L → LState G L → ℝ) (hK : ∀ s t, 0 ≤ K s t)
    (hrow : ∀ s, ∑ t, K s t = 1) (hsym : ∀ s t, K s t = K t s)
    (A : Finset V) (hi : Indep G A)
    (hoff : ∀ s t, 0 < K s t → ∀ y ∉ A, s.1.val y = t.1.val y)
    (F : LState G L → ℝ) :
    edge100 K F ≤ 2 * ∑ y ∈ A, condVar (experiment L {y} 0) F := by
  refine (edge100_fibre K hK hrow hsym (lab L A 0) ?_ F).trans
    (mul_le_mul_of_nonneg_left (Product48.both L 0 F A hi).2 (by norm_num))
  intro s t h
  funext y
  by_cases hy : y ∈ A
  · simp [lab,skip,hy]
  simp [lab,hy,hoff s t h y hy]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.edge100_mean
#print axioms PaperB.Redraw93.edge100_fibre
#print axioms PaperB.Redraw93.edge100_indep
