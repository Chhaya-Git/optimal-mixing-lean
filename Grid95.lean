module
public import Adapt95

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

/-- Average of a local statistic after simultaneous redraw of all
eligible independent neighbours. -/
def grid (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m : ℝ) (x : V) (s : V → C) (f : (V → C) → ℝ) :=
  (fullRule G blank A).expect Z m (Shape45.S G x x x) s f

theorem grid_local {f : (V → C) → ℝ} (hf : ∀ s t, agrees G s t x → f s = f t)
    (h : ∀ y ∈ near G 2 x, s y = t y) :
    grid G blank A Z m x s f = grid G blank A Z m x t f := by
  have hh (y : V) (hy : y ∈ Shape45.S G x x x) : agrees G s t y :=
    close_agree (fun z hz => h z (near_step (Shape45.S_sub G x x x hy) 1 hz))
  have he : sites G blank A (pick G blank A Z m (Shape45.S G x x x) s) s =
      sites G blank A (pick G blank A Z m (Shape45.S G x x x) t) t := by
    ext y
    by_cases hy : y ∈ Shape45.S G x x x
    · have ha := hh y hy
      unfold sites pick
      rw [mem_inter,mem_inter,mem_filter,mem_filter,ha.flex blank A]
      simp only [ha.1,size,ha.options blank A]
    · simp [sites,pick,hy]
  unfold grid Rule.expect
  rw [he]
  refine avg_congr _ _ _ (near G 1 x) (fun a b hab => hf a b (close_agree hab)) _ ?_ _ _ ?_
  · intro y hy i
    have ha := hh y (mem_filter.mp (mem_inter.mp (mem_toList.mp hy)).1).1
    apply full_same
    simp only [actual,ha.1,ha.options blank A]
  · intro y hy
    apply h
    rw [show 2 = 1+1 by rfl,near_succ]
    exact mem_union_left _ hy

def meanSize (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m : ℝ) (x : V) (s : V → C) :=
  grid G blank A Z m x s (fun t => (size G blank A t x:ℝ))

def high (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m u : ℝ) (x : V) (s : V → C) :=
  ind (2*u ≤ meanSize G blank A Z m x s)

def gridError (G : Network V) (blank : C) (A : V → Finset C) (Z : Finset V)
    (m u : ℝ) (x : V) (s : V → C) :=
  (ind (short G blank A u s x) -
    grid G blank A Z m x s (fun t => ind (short G blank A u t x))) * high G blank A Z m u x s

theorem gridError_local (h : ∀ y ∈ near G 2 x, s y = t y) :
    gridError G blank A Z m u x s = gridError G blank A Z m u x t := by
  have h₁ : ∀ y ∈ near G 1 x, s y = t y := by
    intro y hy
    apply h
    rw [show 2 = 1+1 by rfl,near_succ]
    exact mem_union_left _ hy
  have hi (a b : V → C) (ha : agrees G a b x) :
      ind (short G blank A u a x) = ind (short G blank A u b x) := by
    rw [propext (local_size G blank A u x a b ha)]
  have hm (a b : V → C) (ha : agrees G a b x) :
      (size G blank A a x:ℝ) = (size G blank A b x:ℝ) := by
    simp only [size,ha.options blank A]
  unfold gridError high meanSize
  rw [hi s t (close_agree h₁),grid_local hi h,grid_local hm h]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.grid_local
#print axioms PaperB.Redraw93.gridError_local
