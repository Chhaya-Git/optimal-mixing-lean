module
public import Shuffle90
public import Classes89
public import Proper90
public import SimpleBM50
public import Realise90

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real SlotsBF50

variable {V α : Type*} {d m : ℕ}

/-- Number of neighbours of x with colour i. -/
def neighbourCount [DecidableEq α] (G : Network V) (c : V → α) (x : V) (i : α) :=
  ((G.nb x).filter fun y => c y = i).card

/-- Number of neighbours of x with colour i that are also in F. -/
def neighbourFlexible [DecidableEq α] (G : Network V) (c : V → α)
    (F : Finset V) (x : V) (i : α) :=
  ((G.nb x).filter fun y => c y = i ∧ y ∈ F).card

/-- The graph score tests coverage of R x and charges e⁻¹ for each required
colour whose only neighbour with that colour belongs to F. -/
def vertexScore [DecidableEq α] (G : Network V) (c : V → α) (F : Finset V)
    (R : V → Finset α) (x : V) : ℝ :=
  if ∀ i ∈ R x, 0 < neighbourCount G c x i then
    exp (-(↑(((R x).filter (fun i =>
      neighbourCount G c x i = 1 ∧ neighbourFlexible G c F x i = 1)).card) : ℝ))
  else 0

variable [Fintype V]

theorem profile_allowed_of_proper (e : Deals V d m) (hs : EdgeBL50.Simple (source e) univ)
    (c : V → α) (blank : α) (F Y : Finset V)
    (proper : ∀ x, c x ≠ blank → ∀ y ∈ (GraphBM50.network (source e)).nb x, c y ≠ c x) :
    allowed (profileAllowed blank) (profile c F Y ∘ source e) := by
  intro j
  by_cases h : c (source e (j,false)) = blank
  · exact Or.inl h
  · have hn : source e (j,true) ∈ (GraphBM50.network (source e)).nb (source e (j,false)) :=
      (EdgeBL50.adjacent hs).mpr ⟨(j,false), rfl, rfl⟩
    exact Or.inr (Or.inr (Ne.symm (proper _ h _ hn)))

theorem deal_word_score [DecidableEq α] (e : Deals V d m)
    (hs : EdgeBL50.Simple (source e) univ)
    (c : V → α) (F Y : Finset V) (R : V → Finset α) (x : V) :
    wordScore (R x) (fun j => observe (target d m (profile c F Y) e (x,j))) =
      vertexScore (GraphBM50.network (source e)) c F R x := by
  let w := fun j => observe (target d m (profile c F Y) e (x,j))
  let G := GraphBM50.network (source e)
  have ht : wordTotal 0 w = neighbourCount G c x := by
    funext i
    have h := sum_opposite_neighbours e hs x (fun y => if c y = i then (1 : ℕ) else 0)
    rw [wordTotal, Pi.zero_apply, zero_add]
    exact h.trans (by simp [neighbourCount, G])
  have hf : wordFlexible 0 w = neighbourFlexible G c F x := by
    funext i
    have h := sum_opposite_neighbours e hs x
      (fun y => if c y = i ∧ y ∈ F then (1 : ℕ) else 0)
    simpa [wordFlexible, neighbourFlexible, w, G, observe, target, profile] using h
  change wordScore (R x) w = vertexScore G c F R x
  unfold wordScore vertexScore
  rw [ht, hf]

end PaperB.Penalty87

#print axioms PaperB.Penalty87.profile_allowed_of_proper
#print axioms PaperB.Penalty87.deal_word_score
