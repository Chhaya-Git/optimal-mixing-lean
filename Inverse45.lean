module
public import Green44
public import Clipped44

@[expose] public section

open scoped Classical
noncomputable section
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind)

namespace Inverse45

variable {V : Type*} [Fintype V]

/-- A function with `∑ f² ≤ 0` vanishes. -/
lemma eq_zero_of_sum_sq_nonpos (f : V → ℝ) (h : ∑ x, (f x)^2 ≤ 0) (x : V) : f x = 0 := by
  have h0 : ∑ x, (f x)^2 = 0 := le_antisymm h (sum_nonneg fun x _ => sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (f x))).mp h0 x (mem_univ x)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- `f ↦ f - L f` is surjective. -/
lemma solve (L : V → V → ℝ)
    (norm : ∀ f : V → ℝ, 4 * ∑ x, (∑ y, L x y * f y)^2 ≤ ∑ x, (f x)^2) (b : V → ℝ) :
    ∃ f : V → ℝ, ∀ x, f x - ∑ y, L x y * f y = b x := by
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) := LinearMap.id - Matrix.mulVecLin (Matrix.of L)
  have hT : ∀ f x, T f x = f x - ∑ y, L x y * f y := by
    intro f x
    simp [T, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hfix : ∀ x, ∑ y, L x y * f y = f x := fun x => by
      have := congrFun hf x
      rw [hT] at this
      simp at this
      linarith
    have h := norm f
    simp_rw [hfix] at h
    funext x
    exact eq_zero_of_sum_sq_nonpos f (by linarith) x
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.mp hinj b
  exact ⟨f, fun x => by rw [← hT, hf]⟩

/-- Solutions of `f - L f = e_y` are nonnegative. -/
lemma nonneg_of_solve (L : V → V → ℝ) (nn : ∀ x y, 0 ≤ L x y)
    (norm : ∀ f : V → ℝ, 4 * ∑ x, (∑ y, L x y * f y)^2 ≤ ∑ x, (f x)^2)
    (y : V) (f : V → ℝ) (hf : ∀ x, f x - ∑ z, L x z * f z = if x = y then 1 else 0)
    (x : V) : 0 ≤ f x := by
  set n : V → ℝ := fun x => max (-f x) 0 with hn
  have hn0 : ∀ x, 0 ≤ n x := fun x => le_max_right _ _
  have hLn0 : ∀ x, 0 ≤ ∑ z, L x z * n z :=
    fun x => sum_nonneg fun z _ => mul_nonneg (nn x z) (hn0 z)
  have hle : ∀ x, n x ≤ ∑ z, L x z * n z := by
    intro x
    by_cases hx : f x < 0
    · have hnx : n x = -f x := max_eq_left (by linarith)
      have hlow : ∑ z, L x z * f z ≥ -∑ z, L x z * n z := by
        rw [← sum_neg_distrib]
        refine sum_le_sum fun z _ => ?_
        have : -n z ≤ f z := by
          simp only [hn]
          rcases le_total (-f z) 0 with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        nlinarith [nn x z]
      have hδ : (0 : ℝ) ≤ if x = y then 1 else 0 := by split_ifs <;> norm_num
      have := hf x
      linarith
    · have : n x = 0 := max_eq_right (by linarith)
      rw [this]; exact hLn0 x
  have hsq : ∑ x, (n x)^2 ≤ ∑ x, (∑ z, L x z * n z)^2 :=
    sum_le_sum fun x _ => pow_le_pow_left₀ (hn0 x) (hle x) 2
  have h := norm n
  have hz := eq_zero_of_sum_sq_nonpos n (by linarith [sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (n x)]) x
  have : -f x ≤ n x := le_max_left _ _
  linarith

/-- Solutions of `f - L f = e_y` are bounded by `2`. -/
lemma le_two_of_solve (L : V → V → ℝ)
    (norm : ∀ f : V → ℝ, 4 * ∑ x, (∑ y, L x y * f y)^2 ≤ ∑ x, (f x)^2)
    (y : V) (f : V → ℝ) (hf : ∀ x, f x - ∑ z, L x z * f z = if x = y then 1 else 0)
    (x : V) : f x ≤ 2 := by
  have hLf : ∀ x, ∑ z, L x z * f z = f x - (if x = y then 1 else 0) := fun x => by
    linarith [hf x]
  have h := norm f
  simp_rw [hLf] at h
  have hexp : ∑ x, (f x - (if x = y then 1 else 0))^2 = ∑ x, (f x)^2 - 2 * f y + 1 := by
    have : ∀ x, (f x - (if x = y then (1:ℝ) else 0))^2
        = (f x)^2 - 2 * (if x = y then f x else 0) + (if x = y then 1 else 0) := by
      intro x; split_ifs <;> ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp
  rw [hexp] at h
  have hS : ∀ w, (f w)^2 ≤ ∑ x, (f x)^2 := fun w =>
    single_le_sum (f := fun x => (f x)^2) (fun x _ => sq_nonneg _) (mem_univ w)
  have hy : f y ≤ 2 := by nlinarith [hS y]
  nlinarith [hS x, hS y]

theorem exists_green (L : V → V → ℝ) (nn : ∀ x y, 0 ≤ L x y) (symm : ∀ x y, L x y = L y x)
    (norm : ∀ f : V → ℝ, 4 * ∑ x, (∑ y, L x y * f y)^2 ≤ ∑ x, (f x)^2) :
    ∃ Z : V → V → ℝ, (∀ x y, 0 ≤ Z x y) ∧ (∀ x y, Z x y ≤ 2) ∧
      (∀ x y, Z x y = Z y x) ∧
      (∀ x y, Z x y = (if x = y then 1 else 0) + ∑ z, L x z * Z z y) ∧
      (∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * L w y) := by
  choose g hg using fun y : V => solve L norm (fun x => if x = y then 1 else 0)
  have hsymm : ∀ x y, g y x = g x y := by
    intro x y
    have h1 : ∑ a, g x a * (g y a - ∑ b, L a b * g y b) = g x y := by
      simp_rw [hg y]; simp
    have h2 : ∑ a, (g x a - ∑ b, L a b * g x b) * g y a = g y x := by
      simp_rw [hg x]; simp
    have h3 : ∑ a, g x a * (∑ b, L a b * g y b) = ∑ a, (∑ b, L a b * g x b) * g y a := by
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [symm b a]; ring
    have h4 : ∑ a, g x a * (g y a - ∑ b, L a b * g y b)
        = ∑ a, (g x a - ∑ b, L a b * g x b) * g y a := by
      simp_rw [mul_sub, sub_mul, sum_sub_distrib, h3]
    linarith
  refine ⟨fun x y => g y x, fun x y => nonneg_of_solve L nn norm y (g y) (hg y) x,
    fun x y => le_two_of_solve L norm y (g y) (hg y) x, hsymm, ?_, ?_⟩
  · intro x y; linarith [hg y x]
  · intro x y
    have h := hg x y
    have : ∑ w, g w x * L w y = ∑ w, L y w * g x w :=
      sum_congr rfl fun w _ => by rw [hsymm w x, symm w y, mul_comm]
    simp only [this, hsymm x y]
    have hxy : (if y = x then (1:ℝ) else 0) = if x = y then 1 else 0 := by
      by_cases hxy : x = y <;> simp [hxy, eq_comm]
    linarith

end Inverse45

#print axioms Inverse45.exists_green
