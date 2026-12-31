module
public import Shuffle90
public import SimpleBM50

@[expose] public section

/-! In a simple deal, the opposite ends of the stubs of one vertex
enumerate its neighbours exactly once. -/
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset SlotsBF50

variable {V I : Type*} [Fintype V] {d m : ℕ}

/-- A simple deal realises a regular network. -/
theorem deal_regular (e : Deals V d m) (hs : EdgeBL50.Simple (source e) univ)
    (x : V) : ((GraphBM50.network (source e)).nb x).card = d := by
  rw [← GraphBM50.degree hs]
  have h := congrFun (SlotsBF50.law e (id : V → V)) x
  have h0 : HistBE50.freq (id : V → V) x = 1 := by
    rw [HistBE50.sum]
    simp
  exact h.trans ((congrArg (· * d) h0).trans (one_mul d))

/-- Reindex an arbitrary sum on the stubs of x by the neighbours of x. -/
theorem sum_opposite_neighbours {A : Type*} [AddCommMonoid A]
    (e : Deals V d m) (hs : EdgeBL50.Simple (source e) univ) (x : V) (F : V → A) :
    (∑ j : Fin d, F (source e (opposite m (e.symm (x,j))))) =
      ∑ y ∈ (GraphBM50.network (source e)).nb x, F y := by
  have hx (j : Fin d) : source e (e.symm (x,j)) = x := by simp [source]
  refine sum_bij (fun j _ => source e (opposite m (e.symm (x,j)))) ?_ ?_ ?_ ?_
  · intro j _
    exact (EdgeBL50.adjacent hs).mpr ⟨_, hx j, rfl⟩
  · intro j _ k _ he
    have h := GraphBM50.point hs ((hx j).trans (hx k).symm) he
    exact (Prod.mk.inj (e.symm.injective h)).2
  · intro y hy
    obtain ⟨s,hx',hy'⟩ := (EdgeBL50.adjacent hs).mp hy
    have he : (x,(e s).2) = e s := Prod.ext hx'.symm rfl
    refine ⟨(e s).2, mem_univ _, ?_⟩
    rw [he, e.symm_apply_apply]
    exact hy'
  · intro j _
    rfl

/-- The observed target word counts every directed incidence of the
source class, including both directions of internal edges. -/
theorem observed_table [Fintype I] [DecidableEq I] (e : Deals V d m)
    (hs : EdgeBL50.Simple (source e) univ) (t : V → I) (z : V) :
    HistBE50.freq (observed d m t z e) =
      tableRow (GraphBM50.network (source e)) t z := by
  funext i
  rw [HistBE50.sum, tableRow, Fintype.sum_prod_type, ← sum_coe_sort (sourceClass t z)]
  apply sum_congr rfl
  intro x _
  rw [← sum_opposite_neighbours e hs x.val (fun y => if i = t y then 1 else 0)]
  apply sum_congr rfl
  intro j _
  simp [observed, target, eq_comm]
  rfl

end PaperB.Penalty87

#print axioms PaperB.Penalty87.deal_regular
#print axioms PaperB.Penalty87.sum_opposite_neighbours
#print axioms PaperB.Penalty87.observed_table
