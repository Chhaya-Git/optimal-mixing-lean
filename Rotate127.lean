module
public import Tour127

@[expose] public section

/-! Any port in the support of a cycle can be used as the initial outgoing
port. Reversing the tour exchanges the two ports at every vertex. -/
noncomputable section
open scoped Classical Fin.CommRing
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {V : Type} {d j : ℕ}

theorem tour_reindex127 {x y : tour127 V d j} {f : Fin (j+1) → Fin (j+1)}
    {g : Bool → Bool} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ k b, port127 y k b = port127 x (f k) (g b)) :
    support127 y = support127 x := by
  refine Subset.antisymm ?_ ?_
  · intro s hs
    obtain ⟨⟨k,b⟩,_,rfl⟩ := mem_image.mp hs
    exact (h k b).symm ▸ port_mem127 x (f k) (g b)
  intro s hs
  obtain ⟨⟨k,b⟩,_,rfl⟩ := mem_image.mp hs
  obtain ⟨l,rfl⟩ := hf k
  obtain ⟨c,rfl⟩ := hg b
  exact (h l c) ▸ port_mem127 y l c

theorem rotate127 {p : V × Fin d → V × Fin d} {x : tour127 V d j}
    (hp : Function.Involutive p) (hx : runs127 p x) {s : V × Fin d}
    (hs : s ∈ support127 x) :
    ∃ y : tour127 V d j, runs127 p y ∧ support127 y = support127 x ∧ port127 y 0 true = s := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hs
  cases b with
  | false =>
    let y : tour127 V d j := fun k => ((x (i-k)).1, fun c => (x (i-k)).2 (!c))
    have he (k : Fin (j+1)) (c : Bool) : port127 y k c = port127 x (i-k) (!c) := rfl
    refine ⟨y,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
    · intro k l h
      have hh : i-k = i-l := hx.1.1 (by exact h)
      simpa using congrArg (fun a => i-a) hh
    · exact fun k => (hx.1.2 (i-k)).symm
    · intro k
      rw [he,he]
      have hr := hx.2 (i-(k+1))
      rw [show i-(k+1)+1 = i-k by abel] at hr
      exact (congrArg p hr).symm.trans (hp _)
    · refine tour_reindex127 (f:=fun k => i-k) (g:=fun c => !c) ?_ ?_ he
      · exact fun k => ⟨i-k,by simp⟩
      exact fun c => ⟨!c,by simp⟩
    · simp [he]
  | true =>
    let y : tour127 V d j := fun k => x (i+k)
    have he (k : Fin (j+1)) (c : Bool) : port127 y k c = port127 x (i+k) c := rfl
    refine ⟨y,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
    · intro k l h
      have hh : i+k = i+l := hx.1.1 (by exact h)
      exact add_left_cancel hh
    · exact fun k => hx.1.2 (i+k)
    · intro k
      rw [he,he,←add_assoc]
      exact hx.2 (i+k)
    · refine tour_reindex127 (f:=fun k => i+k) (g:=id) ?_ Function.surjective_id he
      exact fun k => ⟨k-i,by simp⟩
    · simp [he]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tour_reindex127
#print axioms PaperB.Overlap107.rotate127
