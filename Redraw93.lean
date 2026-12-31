module
public import Coupons38
public import Release90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real

variable {V C : Type*} [Fintype C] [DecidableEq C]
variable {c : V → C} {F : Finset V} {ℓ : ℝ}

structure Lists (c : V → C) (F : Finset V) where
  legal : V → Finset C
  current : ∀ y, c y ∈ legal y
  flexible : ∀ y ∈ F, 2 ≤ (legal y).card

/-- Uniform mass on the list, zero at sites that cannot change. -/
def Lists.weight (D : Lists c F) (y : V) (i : C) : ℝ :=
  if y ∈ F ∧ i ∈ D.legal y then 1/((D.legal y).card:ℝ) else 0

def Lists.load (D : Lists c F) (G : Network V) (x : V) (i : C) : ℝ :=
  ∑ y ∈ G.nb x, D.weight y i

omit [Fintype C] in
theorem Lists.weight_nonneg (D : Lists c F) (y : V) (i : C) : 0 ≤ D.weight y i := by
  unfold weight
  split <;> positivity

omit [Fintype C] in
theorem Lists.weight_le (D : Lists c F) (y : V) (i : C) : D.weight y i ≤ 1/2 := by
  unfold weight
  split
  · rename_i hy
    have hh : (2:ℝ) ≤ (D.legal y).card := by exact_mod_cast D.flexible y hy.1
    exact one_div_le_one_div_of_le (by norm_num) hh
  · norm_num

theorem Lists.total (D : Lists c F) (y : V) :
    ∑ i, D.weight y i = if y ∈ F then 1 else 0 := by
  by_cases hy : y ∈ F
  · have hh : (0:ℝ) < (D.legal y).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,D.current y⟩)
    simp only [weight,hy,true_and,↓reduceIte]
    rw [← sum_filter,show univ.filter (fun i => i ∈ D.legal y) = D.legal y by ext; simp,
      sum_const,nsmul_eq_mul,mul_one_div,div_self hh.ne']
  · simp [weight,hy]

/-- A flexible site redraws uniformly with probability 1/ℓ. An immovable
site is left alone. This definition may be used on any retained set. -/
def Lists.draw (D : Lists c F) (h : 2 ≤ ℓ) (y : V) : Coupon.Draw C where
  p i := (if i = c y then 1 - (if y ∈ F then 1 else 0)/ℓ else 0) + D.weight y i / ℓ
  pos i := by
    have hp : 0 < ℓ := by linarith
    have hw := D.weight_nonneg y i
    apply add_nonneg _ (div_nonneg hw hp.le)
    split
    · apply sub_nonneg.mpr
      rw [div_le_iff₀ hp]
      split <;> linarith
    · exact le_rfl
  total := by
    rw [sum_add_distrib,←sum_div,D.total,sum_ite_eq']
    simp

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Lists.total
#print axioms PaperB.Redraw93.Lists.draw
