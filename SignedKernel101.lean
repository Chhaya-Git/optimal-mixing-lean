module
public import SignedStates101

@[expose] public section

/-! A fixed mark and fixed dummy colours give a copy of the full graph
with a fixed mask. Pull back any independent-set rule on this copy. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Independent44 Rare44
set_option maxHeartbeats 1200000

variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {U : Finset V} {σ : G.State C} {x : V}
    {a : ↥(Pins50.lists G U σ x)}

abbrev Family (G : Network V) (C : Type*) [Fintype C] :=
  ∀ A : V → Finset (Option C), Rule G none A

variable (Q : Family G C) (J : Finset V)
    {s t : Space G U σ x a}

def kernel (s t : Space G U σ x a) :=
  if fixed s t then (Q (masks s)).mass J (colour s) (colour t) else 0

theorem kernel_nn (s t : Space G U σ x a) : 0 ≤ kernel Q J s t := by
  rw [kernel]
  split
  · rw [Rule.formula]
    exact mul_nonneg (ind_nonneg _) (prod_nonneg fun _ _ => Coupon.Draw.pos _ _)
  exact le_rfl

theorem kernel_fixed (h : 0 < kernel Q J s t) : fixed s t := by
  by_contra he
  rw [kernel,ite_eq_right he] at h
  exact (lt_irrefl _) h

theorem kernel_colour (h : 0 < kernel Q J s t) (y : V) (hy : y ∉ J) :
    colour s y = colour t y := by
  have hst := kernel_fixed Q J h
  rw [kernel,ite_eq_left hst] at h
  exact (Rule.frozen h.ne' y hy).symm

theorem kernel_off (h : 0 < kernel Q J s t) (y : V) (hy : y ∉ J.erase x) :
    s.val.val y = t.val.val y := by
  by_cases hm : y ∈ U ∧ y ≠ x
  · have h' := kernel_colour Q J h y (fun hj => hy (mem_erase.mpr ⟨hm.2,hj⟩))
    rw [value,value,ite_eq_left hm.1,ite_eq_left hm.1] at h'
    exact Option.some.inj h'
  exact kernel_fixed Q J h y hm

theorem kernel_symm (hi : Indep G J) (s t : Space G U σ x a) :
    kernel Q J s t = kernel Q J t s := by
  by_cases h : fixed s t
  · rw [kernel,kernel,ite_eq_left h,ite_eq_left h.symm,← h.masks_eq]
    exact Rule.balance _ hi (adm s) (by rw [h.masks_eq]; exact adm t)
  have h' : ¬fixed t s := fun h' => h h'.symm
  simp [kernel,h,h']

/-- All terminal statistics can be computed directly in the original
model, using the mask determined at the start of the experiment. -/
theorem kernel_sum (hi : Indep G J) (s : Space G U σ x a)
    (f : (V → Option C) → ℝ) :
    ∑ t, kernel Q J s t * f (colour t) =
      average ((Q (masks s)).draw (colour s)) f
        (sites G none (masks s) J (colour s)).toList (colour s) := by
  let M := (Q (masks s)).mass J (colour s)
  let P (z : V → Option C) := Admissible G none (masks s) z ∧ ∀ y, z y ≠ none
  rw [avg_atoms]
  change _ = ∑ z, M z * f z
  calc
    _ = ∑ t ∈ univ.filter (fixed s), M (colour t) * f (colour t) := by
      simp only [sum_filter,kernel,ite_mul,zero_mul,M]
    _ = ∑ z ∈ univ.filter P, M z * f z := by
      refine sum_bij (fun t _ => colour t) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        have he : fixed s t := (mem_filter.mp ht).2
        refine mem_filter.mpr ⟨mem_univ _,?_,nonblank t⟩
        rw [he.masks_eq]
        exact adm t
      · exact fun _ ht _ hu he =>
          fixed_inj (mem_filter.mp ht).2 (mem_filter.mp hu).2 he
      intro z hz
      obtain ⟨t,ht,hc⟩ := fixed_surj s z (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
      exact ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,hc⟩
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro z hz hn
      have he : M z = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hz,Rule.valid hi (adm s) h,
          fun y hy => nonblank s y ((Rule.exterior_eq (adm s) h y).mp hy)⟩)
      rw [he,zero_mul]

theorem kernel_row (hi : Indep G J) (s : Space G U σ x a) :
    ∑ t, kernel Q J s t = 1 := by
  simpa only [mul_one,average_const] using kernel_sum Q J hi s (fun _ => 1)

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.kernel_nn
#print axioms PaperB.Redraw93.Signed101.kernel_symm
#print axioms PaperB.Redraw93.Signed101.kernel_sum
#print axioms PaperB.Redraw93.Signed101.kernel_row
#print axioms PaperB.Redraw93.Signed101.kernel_off
