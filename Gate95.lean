module
public import Grid95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

variable {Z : Finset V} {m : ℝ}

variable {x y : V} {u : ℝ}

theorem grid_bound (G : Network V) (blank : C) (A : V → Finset C)
    (Z : Finset V) (m u : ℝ) (x : V) (s : V → C) :
    |gridError G blank A Z m u x s| ≤ 1 := by
  let f := fun t => ind (short G blank A u t x)
  have h₀ (t : V → C) : 0 ≤ f t := ind_nonneg _
  have h₁ (t : V → C) : f t ≤ 1 := by unfold f ind; split <;> norm_num
  have hl : 0 ≤ grid G blank A Z m x s f := by
    unfold grid Rule.expect
    exact (average_const _ _ _ 0).symm.le.trans (average_mono _ h₀ _ _)
  have hu : grid G blank A Z m x s f ≤ 1 := by
    unfold grid Rule.expect
    exact (average_mono _ h₁ _ _).trans (average_const _ _ _ 1).le
  change |(f s - grid G blank A Z m x s f)*high G blank A Z m u x s| ≤ 1
  unfold high ind
  split
  · rw [mul_one]
    exact abs_le.mpr ⟨by linarith [h₀ s],by linarith [h₁ s]⟩
  · simp

/-- The gate uses the conditional mean, which is fixed throughout the
chosen fibre even if the centre changes length class. -/
theorem grid_factor (hs : Admissible G blank A s) (Z : Finset V) (m u : ℝ)
    (hf : y ∉ near G 3 x) (f : (V → C) → ℝ) :
    grid G blank A Z m x s (fun t => f t *
      (high G blank A Z m u x t * gridError G blank A Z m u y t)) =
    grid G blank A Z m x s f * (high G blank A Z m u x s * gridError G blank A Z m u y s) := by
  unfold grid
  rw [Rule.expand,Rule.expand,sum_mul]
  apply sum_congr rfl
  intro t _
  by_cases h : (fullRule G blank A).adapt Z m (Shape45.S G x x x) s t = 0
  · rw [h,zero_mul,zero_mul,zero_mul]
  have he : high G blank A Z m u x s = high G blank A Z m u x t := by
    unfold high meanSize grid
    rw [full_expect (Shape45.S_indep G x x x) hs h]
  have hg : gridError G blank A Z m u y t = gridError G blank A Z m u y s := by
    apply gridError_local
    intro z hz
    unfold Rule.adapt at h
    exact Rule.frozen h z fun hm => disjoint_left.mp (far_disjoint (k:=2) hf)
      (Shape45.S_sub G x x x (mem_filter.mp hm).1) hz
  rw [he,hg,mul_assoc]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.grid_bound
#print axioms PaperB.Redraw93.grid_factor
