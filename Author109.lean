module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The hit factors after deleting one column in §23

How much can the product of Poisson hit probabilities decrease? For
the special row we use concavity down to mass zero. For every other
row the loss is proportional to the decrease in its mean. This keeps
the error proportional to the mass of the deleted column.
-/

noncomputable section
namespace PaperB.OneColumn
open Real Finset
set_option maxHeartbeats 800000

def hit (x : ℝ) := 1-exp (-x)

theorem nonnegative {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hit x := by
  unfold hit
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

theorem tangent (x y : ℝ) : exp x * (1+(y-x)) ≤ exp y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, show x+(y-x) = y by ring, add_comm (y-x)] at h
  exact h

/-- The exceptional row may lose all its mass. No division by its
hit probability is used. In §23 take t = (d-d^(2/3))/d and x = d*m. -/
theorem special (x : ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*hit x ≤ hit (t*x) := by
  have a := tangent (-(t*x)) 0
  rw [Real.exp_zero] at a
  have b := tangent (-(t*x)) (-x)
  unfold hit
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left b ht]

/-- x and y are the old and new means, before any renormalisation.
The common lower bound L satisfies exp(-L) ≤ 1/2. -/
theorem single {x y L : ℝ} (hl : exp (-L) ≤ 1/2)
    (hy : L ≤ y) (hx : y ≤ x) :
    hit x ≤ exp (2*exp (-L)*(x-y)) * hit y := by
  have he := Real.exp_le_exp.mpr (neg_le_neg hy)
  have hp : 1/2 ≤ hit y := by unfold hit; linarith only [hl,he]
  have h₁ : hit x - hit y ≤ exp (-L)*(x-y) := by
    unfold hit
    linarith only [tangent (-y) (-x),mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hx)]
  have h₂ := Real.add_one_le_exp (2*exp (-L)*(x-y))
  linarith only [h₁,mul_le_mul_of_nonneg_left hp
    (mul_nonneg (show 0 ≤ 2*exp (-L) by positivity) (sub_nonneg.mpr hx)),
    mul_le_mul_of_nonneg_right h₂ (by linarith only [hp] : 0 ≤ hit y)]

theorem other_rows {α : Type} (S : Finset α) {x y : α → ℝ} {L B : ℝ}
    (hl : exp (-L) ≤ 1/2) (hy : ∀ i ∈ S, L ≤ y i) (hx : ∀ i ∈ S, y i ≤ x i)
    (budget : ∑ i ∈ S, (x i-y i) ≤ B) :
    exp (-(2*exp (-L)*B)) * ∏ i ∈ S, hit (x i) ≤ ∏ i ∈ S, hit (y i) := by
  have nn (w : ℝ) (hw : L ≤ w) : 0 ≤ hit w := by
    unfold hit
    linarith only [hl,Real.exp_le_exp.mpr (neg_le_neg hw)]
  have h := prod_le_prod₀ (s := S) (fun i hi => nn (x i) ((hy i hi).trans (hx i hi)))
    (fun i hi => single hl (hy i hi) (hx i hi))
  rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at h
  have h' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left budget
    (show 0 ≤ 2*exp (-L) by positivity))
  have p := h.trans (mul_le_mul_of_nonneg_right h'
    (prod_nonneg (fun i hi => nn _ (hy i hi))))
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact p

/-- Finite lower bound conditional on the Poisson comparison. The input
comparison must still be established for the word distribution. Here B
bounds the total deleted mean on the ordinary rows, and P is the joint
probability of a missing column and coverage of all rows. -/
theorem one_missing {α : Type} (S : Finset α) {x y : α → ℝ}
    {L B t m p₀ E u tail P : ℝ}
    (hl : exp (-L) ≤ 1/2) (hy : ∀ i ∈ S, L ≤ y i) (hx : ∀ i ∈ S, y i ≤ x i)
    (budget : ∑ i ∈ S, (x i-y i) ≤ B)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : 0 ≤ m) (hp : 0 < p₀) (hu : 0 ≤ u)
    (base : p₀ * exp (-E) ≤ ∏ i ∈ S, hit (x i))
    (comparison : u * (hit (t*m) * ∏ i ∈ S, hit (y i)) - tail ≤ P) :
    u * t * exp (-E-2*exp (-L)*B) * hit m - tail/p₀ ≤ P/p₀ := by
  have h := other_rows S hl hy hx budget
  have h₁ := (mul_le_mul_of_nonneg_left base (Real.exp_pos (-(2*exp (-L)*B))).le).trans h
  have hn := nonnegative hm
  have h₂ := mul_le_mul (special m ht ht') h₁
    (by positivity) (nonnegative (mul_nonneg ht hm))
  have h₃ := mul_le_mul_of_nonneg_left h₂ hu
  rw [sub_eq_add_neg (-E),Real.exp_add,sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
  linarith only [comparison,h₃]

end PaperB.OneColumn

#print axioms PaperB.OneColumn.nonnegative
#print axioms PaperB.OneColumn.tangent
#print axioms PaperB.OneColumn.special
#print axioms PaperB.OneColumn.single
#print axioms PaperB.OneColumn.other_rows
#print axioms PaperB.OneColumn.one_missing
