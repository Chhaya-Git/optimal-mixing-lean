module
public import Star67

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t} {E T : Finset V}

lemma factors {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ L) (hl : L < 1) :
    exp (-(u/(1-L))) ≤ 1-u ∧ 1-u ≤ exp (-u) := by
  constructor
  · have h : 0 < 1-L := by linarith
    have h' : 0 < 1-u := by linarith
    rw [exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    calc
      1 ≤ (1-u)*(u/(1-L)+1) := by field_simp; nlinarith
      _ ≤ (1-u)*exp (u/(1-L)) := mul_le_mul_of_nonneg_left (add_one_le_exp _) h'.le
  linarith [add_one_le_exp (-u)]

omit [Fintype V] in
theorem compare (p : V → ℝ) (hp : ∀ y, 0 ≤ p y) (hp' : ∀ y, p y ≤ L)
    (hl : L < 1) (D : Finset V) :
    exp (-((∑ y ∈ D, p y)/(1-L))) ≤ ∏ y ∈ D, (1-p y) ∧
      ∏ y ∈ D, (1-p y) ≤ exp (-(∑ y ∈ D, p y)) := by
  rw [sum_div,← sum_neg_distrib,← sum_neg_distrib,Real.exp_sum,Real.exp_sum]
  exact ⟨prod_le_prod₀ (fun y _ => (exp_pos _).le)
     (fun y _ => (factors (hp y) (hp' y) hl).1),
    prod_le_prod₀ (fun y _ => sub_nonneg.mpr ((hp' y).trans hl.le))
     (fun y _ => (factors (hp y) (hp' y) hl).2)⟩

theorem sandwich {u a p l r : ℝ} (hp : p = a * u * (1-p))
    (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ u) (hr : u ≤ r) (hm : u ≤ 1) :
    a/(1+a)*l ≤ p ∧ p ≤ a*r := by
  have h := hl.trans hu
  have g : 0 < 1+a*u := by positivity
  have idp : p * (1+a*u) = a*u := by nlinarith
  have np := nonneg_of_mul_nonneg_left (idp.ge.trans' (by positivity)) g
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      a*l ≤ a*u := mul_le_mul_of_nonneg_left hu ha
      _ = p * (1+a*u) := idp.symm
      _ ≤ p * (1+a) := mul_le_mul_of_nonneg_left (by nlinarith) np
  calc
    p ≤ p * (1+a*u) := le_mul_of_one_le_right np (by simp [mul_nonneg ha h])
    _ = a*u := idp
    _ ≤ a*r := mul_le_mul_of_nonneg_left hr ha
#print axioms sandwich

end Vacant67
