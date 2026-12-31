module
public import Boost93
public import GeometryG50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset

variable {V : Type*}

/-- Redraw the flexible neighbours that are not endpoints of edges
inside the centre's neighbourhood. -/
def retained (G : Network V) (F : Finset V) (x : V) :=
  Shape45.S G x x x ∩ F

theorem retained_sub (G : Network V) (F : Finset V) (x : V) :
    retained G F x ⊆ G.nb x :=
  fun _ hy => Shape45.S_sub G x x x (mem_inter.mp hy).1

theorem retained_flex (G : Network V) (F : Finset V) (x : V) :
    retained G F x ⊆ F :=
  fun _ hy => (mem_inter.mp hy).2

theorem retained_indep (G : Network V) (F : Finset V) (x : V) :
    Independent44.Indep G (retained G F x) :=
  fun y hy z hz hz' => Shape45.S_indep G x x x y (mem_inter.mp hy).1 z hz
    (mem_inter.mp hz').1

private theorem omitted_empty {G : Network V} {x : V} (F : Finset V)
    (hi : Independent44.Indep G (G.nb x)) :
    omitted G F (retained G F x) x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy, hmiss⟩ := mem_sdiff.mp hy
  obtain ⟨hn, hf⟩ := mem_inter.mp hy
  have hne : y ≠ x := fun he => G.loopless x (he ▸ hn)
  exact hmiss (mem_inter.mpr ⟨mem_filter.mpr ⟨hn,hne,hne,hi y hn⟩,hf⟩)

/-- Only centres on triangles can lose flexible neighbours. Counting
all neighbours at each such centre suffices. -/
theorem omitted_sum [Fintype V] {G : Network V} {d : ℕ}
    (hr : ∀ x, (G.nb x).card = d) (F : Finset V) :
    (∑ x, ((omitted G F (retained G F x) x).card:ℝ)) ≤
      (d:ℝ)*Rare44.mass (RegularB50.triangle G) := by
  rw [Rare44.mass, mul_sum]
  apply sum_le_sum
  intro x _
  by_cases ht : RegularB50.triangle G x
  · rw [Rare44.ind_pos ht, mul_one, Nat.cast_le, ← hr x]
    exact card_le_card fun _ hy => (mem_inter.mp (mem_sdiff.mp hy).1).1
  · have hi : Independent44.Indep G (G.nb x) := not_not.mp ht
    rw [omitted_empty F hi, Rare44.ind_neg ht]
    simp

end PaperB.Redraw93
#print axioms PaperB.Redraw93.retained_sub
#print axioms PaperB.Redraw93.retained_flex
#print axioms PaperB.Redraw93.retained_indep
#print axioms PaperB.Redraw93.omitted_sum
