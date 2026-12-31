module
public import Mathlib

@[expose] public section

open Finset

set_option linter.unusedSectionVars false

namespace Zero44

variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

/-- Original factor at site `i`: zero gets `z0 i`, name `h` gets `z i h + e i h`. -/
def fOld (z0 : I → ℝ) (z e : I → H → ℝ) (i : I) (a : Option H) : ℝ :=
  Option.elim a (z0 i) (fun h => z i h + e i h)

/-- Substituted factor: extra increments moved to zero at price `Λ i`. -/
def gNew (z0 : I → ℝ) (z e : I → H → ℝ) (Λ : I → ℝ) (i : I) (a : Option H) : ℝ :=
  Option.elim a (z0 i + Λ i * ∑ h, e i h) (fun h => z i h)

/-- Mixed product: sites in `S` substituted, the rest original. -/
def mix (z0 : I → ℝ) (z e : I → H → ℝ) (Λ : I → ℝ) (S : Finset I)
    (x : I → Option H) : ℝ :=
  ∏ j, if j ∈ S then gNew z0 z e Λ j (x j) else fOld z0 z e j (x j)

/-- Fibre regrouping at one site. -/
lemma sum_fibre (i : I) (Φ : (I → Option H) → ℝ) :
    ∑ x, Φ x = ∑ y : ({j // j ≠ i} → Option H),
      ∑ a : Option H, Φ ((Equiv.piSplitAt i (fun _ => Option H)).symm (a, y)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.piSplitAt i (fun _ => Option H)).trans
    (Equiv.prodComm _ _)) _ _ (fun x => by
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.snd_swap, Prod.fst_swap,
        Prod.mk.eta, Equiv.symm_apply_apply])

lemma split_update (i : I) (a : Option H) (y : {j // j ≠ i} → Option H) :
    (Equiv.piSplitAt i (fun _ => Option H)).symm (a, y) =
      Function.update ((Equiv.piSplitAt i (fun _ => Option H)).symm (none, y)) i a := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hj]

/-- Product over the sites other than `i`. -/
def rest (z0 : I → ℝ) (z e : I → H → ℝ) (Λ : I → ℝ) (S : Finset I) (i : I)
    (x : I → Option H) : ℝ :=
  ∏ j ∈ univ.erase i, if j ∈ S then gNew z0 z e Λ j (x j) else fOld z0 z e j (x j)

lemma mix_old (z0 : I → ℝ) (z e : I → H → ℝ) (Λ : I → ℝ) (S : Finset I) (i : I)
    (hi : i ∉ S) (x : I → Option H) :
    mix z0 z e Λ S x = fOld z0 z e i (x i) * rest z0 z e Λ S i x := by
  unfold mix rest
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), if_neg hi]

lemma mix_new (z0 : I → ℝ) (z e : I → H → ℝ) (Λ : I → ℝ) (S : Finset I) (i : I)
    (x : I → Option H) :
    mix z0 z e Λ (insert i S) x = gNew z0 z e Λ i (x i) * rest z0 z e Λ S i x := by
  unfold mix rest
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), if_pos (mem_insert_self i S)]
  congr 1
  refine prod_congr rfl (fun j hj => ?_)
  have hji : j ≠ i := ne_of_mem_erase hj
  simp [mem_insert, hji]

lemma rest_update (z0 : I → ℝ) (z e : I → H → ℝ) (Λ : I → ℝ) (S : Finset I) (i : I)
    (x : I → Option H) (a : Option H) :
    rest z0 z e Λ S i (Function.update x i a) = rest z0 z e Λ S i x := by
  unfold rest
  refine prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

lemma fOld_nonneg (z0 : I → ℝ) (z e : I → H → ℝ) (hz0 : ∀ i, 0 ≤ z0 i)
    (hz : ∀ i h, 0 ≤ z i h) (he : ∀ i h, 0 ≤ e i h) (i : I) (a : Option H) :
    0 ≤ fOld z0 z e i a := by
  cases a with
  | none => exact hz0 i
  | some h => exact add_nonneg (hz i h) (he i h)

lemma gNew_nonneg (z0 : I → ℝ) (z e : I → H → ℝ) (Λ : I → ℝ) (hz0 : ∀ i, 0 ≤ z0 i)
    (hz : ∀ i h, 0 ≤ z i h) (he : ∀ i h, 0 ≤ e i h) (hΛ : ∀ i, 0 ≤ Λ i) (i : I)
    (a : Option H) : 0 ≤ gNew z0 z e Λ i a := by
  cases a with
  | none => exact add_nonneg (hz0 i) (mul_nonneg (hΛ i) (sum_nonneg fun h _ => he i h))
  | some h => exact hz i h

/-- One-site substitution step. -/
lemma step (w : (I → Option H) → ℝ) (z0 : I → ℝ) (z e : I → H → ℝ) (Λ : I → ℝ)
    (hz0 : ∀ i, 0 ≤ z0 i) (hz : ∀ i h, 0 ≤ z i h) (he : ∀ i h, 0 ≤ e i h)
    (hΛ : ∀ i, 0 ≤ Λ i)
    (hw : ∀ x i h, x i = none → e i h ≠ 0 →
      w (Function.update x i (some h)) ≤ Λ i * w x)
    (S : Finset I) (i : I) (hi : i ∉ S) :
    ∑ x, w x * mix z0 z e Λ S x ≤ ∑ x, w x * mix z0 z e Λ (insert i S) x := by
  simp_rw [mix_old z0 z e Λ S i hi, mix_new z0 z e Λ S i]
  rw [← sub_nonneg, ← sum_sub_distrib, sum_fibre i]
  refine sum_nonneg (fun y _ => ?_)
  rw [Fintype.sum_option]
  set x0 := (Equiv.piSplitAt i (fun _ => Option H)).symm (none, y) with hx0
  have hx0i : x0 i = none := by simp [hx0, Equiv.piSplitAt]
  have hu : ∀ h : H, (Equiv.piSplitAt i (fun _ => Option H)).symm (some h, y) =
      Function.update x0 i (some h) := fun h => split_update i (some h) y
  simp only [hu, rest_update, Function.update_self, hx0i]
  set r := rest z0 z e Λ S i x0
  have hr : 0 ≤ r := prod_nonneg fun j _ => by
    split_ifs
    · exact gNew_nonneg z0 z e Λ hz0 hz he hΛ j _
    · exact fOld_nonneg z0 z e hz0 hz he j _
  have key : ∑ h, w (Function.update x0 i (some h)) * e i h ≤
      ∑ h, Λ i * w x0 * e i h := by
    refine sum_le_sum fun h _ => ?_
    by_cases h0 : e i h = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hw x0 i h hx0i h0) (he i h)
  have hs : ∑ h, (w (Function.update x0 i (some h)) * (gNew z0 z e Λ i (some h) * r) -
      w (Function.update x0 i (some h)) * (fOld z0 z e i (some h) * r)) =
      -(r * ∑ h, w (Function.update x0 i (some h)) * e i h) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun h _ => ?_
    simp only [gNew, fOld, Option.elim]
    ring
  have hs2 : ∑ h, Λ i * w x0 * e i h = Λ i * w x0 * ∑ h, e i h := by rw [mul_sum]
  rw [hs]
  simp only [gNew, fOld, Option.elim]
  nlinarith [mul_le_mul_of_nonneg_left key hr]

/-- Zero-substitution comparison: substituting at all sites simultaneously can only
increase the product moment. -/
theorem zero_substitution (w : (I → Option H) → ℝ) (z0 : I → ℝ) (z e : I → H → ℝ)
    (Λ : I → ℝ) (hz0 : ∀ i, 0 ≤ z0 i) (hz : ∀ i h, 0 ≤ z i h) (he : ∀ i h, 0 ≤ e i h)
    (hΛ : ∀ i, 0 ≤ Λ i)
    (hw : ∀ x i h, x i = none → e i h ≠ 0 →
      w (Function.update x i (some h)) ≤ Λ i * w x) :
    ∑ x, w x * ∏ i, fOld z0 z e i (x i) ≤ ∑ x, w x * ∏ i, gNew z0 z e Λ i (x i) := by
  have h : ∀ S : Finset I, ∑ x, w x * mix z0 z e Λ ∅ x ≤ ∑ x, w x * mix z0 z e Λ S x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert i S hi ih => exact ih.trans (step w z0 z e Λ hz0 hz he hΛ hw S i hi)
  simpa [mix] using h univ

/-- Scalar price comparison. -/
theorem scalar_price (b p : H → ℝ) (Λ p0 : ℝ) (hbp : ∀ h, p h ≤ b h)
    (hp : ∀ h, p h ≤ Λ * p0) :
    ∑ h, max (b h - Λ * p0) 0 ≤ ∑ h, (b h - p h) :=
  sum_le_sum fun h _ => max_le (by linarith [hp h]) (by linarith [hbp h])

/-- Ratio form of the scalar price, for `Λ * p0 > 0`. -/
theorem scalar_price_ratio (b : H → ℝ) (Λ p0 : ℝ) (hpos : 0 < Λ * p0) :
    ∑ h, max (b h - Λ * p0) 0 = Λ * p0 * ∑ h, (max 1 (b h / (Λ * p0)) - 1) := by
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sub, mul_one, mul_max_of_nonneg _ _ hpos.le, mul_div_cancel₀ _ hpos.ne',
    mul_one, ← max_sub_sub_right, sub_self, max_comm]

end Zero44

#print axioms Zero44.zero_substitution
#print axioms Zero44.scalar_price
#print axioms Zero44.scalar_price_ratio
