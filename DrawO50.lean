module
public import Denominator50Replay

@[expose] public section

/-! Product laws on functions and their single-coordinate invariance. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace DrawO50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}

structure Law (p : C → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def weight (p : C → ℝ) (r : I → C) := ∏ x, p (r x)

def E (p : C → ℝ) (f : (I → C) → ℝ) := ∑ r, weight p r * f r

lemma factor (f : I → C → ℝ) :
    (∑ r : I → C, ∏ x, f x (r x)) = ∏ x, ∑ c, f x c := by
  have h := prod_univ_sum (fun _ : I => (univ:Finset C)) f
  have hu : Fintype.piFinset (fun _ : I => (univ:Finset C)) = univ := by ext; simp
  rw [h,hu]

variable {p : C → ℝ}

lemma positive (h : Law p) (r : I → C) : 0 ≤ weight p r :=
  prod_nonneg fun _ _ => h.nonneg _

lemma total (h : Law p) (I : Type*) [Fintype I] :
    E p (fun _ : I → C => 1) = 1 := by
  simp only [E,weight,mul_one]
  rw [factor (fun _ : I => p)]
  simp [h.total]

def switch (x : I) (a : (I → C) × C) := (Function.update a.1 x a.2,a.1 x)

omit [Fintype I] [Fintype C] in
lemma involutive (x : I) : Function.Involutive (switch (C:=C) x) := by
  rintro ⟨r,i⟩
  simp [switch]

omit [Fintype C] in
lemma conserve (p : C → ℝ) (x : I) (r : I → C) (i : C) :
    weight p (Function.update r x i)*p (r x) = weight p r*p i := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ x),← mul_prod_erase _ (fun y => p (r y)) (mem_univ x)]
  have he : ∀ y ∈ univ.erase x, p (Function.update r x i y) = p (r y) :=
    fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  rw [prod_congr rfl he,Function.update_self]
  ring

theorem redraw (h : Law p) (x : I) (f : (I → C) → ℝ) :
    E p (fun r => ∑ i, p i*f (Function.update r x i)) = E p f := by
  let g (a : (I → C) × C) := weight p a.1*p a.2*f a.1
  have ht : (∑ a, g (switch x a)) = ∑ a, g a :=
    Equiv.sum_comp (Function.Involutive.toPerm (switch x) (involutive x)) g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at ht
  simp only [switch,g,conserve] at ht
  simp only [mul_assoc,← mul_sum,← sum_mul,h.total,one_mul] at ht
  exact ht

end DrawO50
#print axioms DrawO50.factor
#print axioms DrawO50.redraw
