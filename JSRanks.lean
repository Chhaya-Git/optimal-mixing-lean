module
public import JSSplit

@[expose] public section

/-! A single uniform ranking answers adaptive requests.  After revealing
the first stub of a pool, the conditional ranks remain exchangeable
under swaps of any two remaining stubs of the same type. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset
set_option maxHeartbeats 1700000

variable {X I : Type} [Fintype X] {A : Finset X} {C : X → I} {j : I}
abbrev Rank (X : Type) [Fintype X] := X ≃ Fin (Fintype.card X)
def pool (A : Finset X) (C : X → I) (j : I) := A.filter fun x => C x = j

def rankSwap (x y : X) (r : Rank X) : Rank X := (Equiv.swap x y).trans r

def symmetric (A : Finset X) (C : X → I) (R : Finset (Rank X)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, C x = C y → ∀ r ∈ R, rankSwap x y r ∈ R

variable {P : Finset X} {R : Finset (Rank X)}

omit [Fintype X] in
theorem swap_mem {x y z : X} (hx : x ∈ A) (hy : y ∈ A) (he : C x = C y)
    (hz : z ∈ pool A C j) : Equiv.swap x y z ∈ pool A C j := by
  obtain ⟨hz',hc⟩ := mem_filter.mp hz
  rw [Equiv.swap_apply_def]
  split
  · subst z; exact mem_filter.mpr ⟨hy,he.symm.trans hc⟩
  split
  · subst z; exact mem_filter.mpr ⟨hx,he.trans hc⟩
  exact hz

def first (hp : P.Nonempty) (r : Rank X) : X := (exists_min_image P r hp).choose

theorem minimum (hp : P.Nonempty) (r : Rank X) :
    first hp r ∈ P ∧ ∀ z ∈ P, r (first hp r) ≤ r z :=
  (exists_min_image P r hp).choose_spec

theorem equivariant (hp : (pool A C j).Nonempty) (r : Rank X)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (he : C x = C y) :
    first hp (rankSwap x y r) = Equiv.swap x y (first hp r) := by
  have m := minimum hp (rankSwap x y r)
  have n := minimum hp r
  apply (rankSwap x y r).injective
  refine le_antisymm (m.2 _ (swap_mem hx hy he n.1)) ?_
  simp only [rankSwap,Equiv.trans_apply,Equiv.swap_apply_self] at *
  exact n.2 _ (swap_mem hx hy he m.1)

theorem fair_rank (hp : (pool A C j).Nonempty) (hr : symmetric A C R) :
    Fair R (pool A C j) (first hp) := by
  refine ⟨fun r _ => (minimum hp r).1,?_⟩
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have he := hx'.trans hy'.symm
  refine ⟨rankSwap x y,?_,fun r hr' h => ⟨hr x hx y hy he r hr',?_⟩⟩
  · intro r s h
    apply Equiv.ext
    intro z
    have w := DFunLike.congr_fun h (Equiv.swap x y z)
    simpa [rankSwap] using w
  rw [equivariant hp r hx hy he,h,Equiv.swap_apply_left]

omit [Fintype X] in
private theorem unaffected {x y t : X} (h : t ≠ x) (j : t ≠ y) :
    Equiv.swap x y t = t := Equiv.swap_apply_of_ne_of_ne h j

theorem next_rank [DecidableEq X] (hp : (pool A C j).Nonempty) (hr : symmetric A C R) (s t : X) :
    symmetric ((A.erase s).erase t) C (R.filter fun r => first hp r = t) := by
  intro x hx y hy he r h
  obtain ⟨hx',hx⟩ := mem_erase.mp hx
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  have hu := (mem_erase.mp hx).2
  have hv := (mem_erase.mp hy).2
  obtain ⟨hr',ht⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hr x hu y hv he r hr',?_⟩
  rw [equivariant hp r hu hv he,ht,unaffected hx'.symm hy'.symm]

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.fair_rank
#print axioms PaperB.Overlap107.Peel.next_rank
