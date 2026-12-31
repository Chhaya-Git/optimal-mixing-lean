module
public import Shape127
public import Unique127
public import Rotate127

@[expose] public section

/-! For a fixed cycle support, the initial outgoing port parametrizes the
directed tours, including cycles of lengths one and two. -/
noncomputable section
open scoped Classical Fin.CommRing
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {V : Type} [Fintype V] {d j : ℕ}

theorem fiber127 {p : V × Fin d → V × Fin d} (hp : Function.Involutive p)
    {s : Finset (V × Fin d)} (hs : s ∈ cycles127 p j) :
    (univ.filter (fun x : tour127 V d j => runs127 p x ∧ support127 x = s)).card =
      2*(j+1) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  have hrun : runs127 p x := (mem_filter.mp hx).2
  rw [←support_card127 hrun.1]
  refine card_bij (fun y _ => port127 y 0 true) ?_ ?_ ?_
  · intro y hy
    rw [←(mem_filter.mp hy).2.2]
    exact port_mem127 _ _ _
  · intro y hy z hz he
    obtain ⟨hy',ey⟩ := (mem_filter.mp hy).2
    obtain ⟨hz',ez⟩ := (mem_filter.mp hz).2
    exact unique127 hy' hz' (ey.trans ez.symm) he
  intro s hs
  obtain ⟨y,hy,ey,he⟩ := rotate127 hp hrun hs
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy,ey⟩,he⟩

theorem total127 (p : V × Fin d → V × Fin d) (hp : Function.Involutive p) (j : ℕ) :
    (univ.filter (fun x : tour127 V d j => runs127 p x)).card =
      (cycles127 p j).card*(2*(j+1)) := by
  have h : Set.MapsTo support127
      ↑(univ.filter (fun x : tour127 V d j => runs127 p x)) ↑(cycles127 p j) :=
    fun x hx => show support127 x ∈ cycles127 p j from mem_image.mpr ⟨x,hx,rfl⟩
  rw [card_eq_sum_card_fiberwise h,←smul_eq_mul,←sum_const]
  refine sum_congr rfl fun s hs => ?_
  rw [filter_filter]
  exact fiber127 hp hs

end PaperB.Overlap107
#print axioms PaperB.Overlap107.fiber127
#print axioms PaperB.Overlap107.total127
