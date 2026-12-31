module
public import Main98
public import ReachBB50

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real Penalty87 Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V C : Type*} {G : Network V} {B : Finset C} {S U : Finset V}
    {d q j p h : ℕ} {ℓ C₀ : ℝ}

/-- Relabel the surviving palette and encode retired colours by none. -/
structure Codec99 (B : Finset C) (p : ℕ) where
  decode : Fin p → C
  encode : C → Option (Fin p)
  inside : ∀ i, decode i ∈ B
  right : ∀ i, encode (decode i) = some i
  left : ∀ x i, encode x = some i → decode i = x
  live : ∀ x, encode x ≠ none ↔ x ∈ B

def codec99 (B : Finset C) (hp : B.card = p) : Codec99 B p := by
  let e : ↥B ≃ Fin p := Fintype.equivFinOfCardEq (by simpa using hp)
  let f := fun x : C => if h : x ∈ B then some (e ⟨x,h⟩) else none
  refine ⟨fun i => (e.symm i).val,f,fun i => (e.symm i).property,?_,?_,?_⟩
  · intro i
    simp [f]
  · intro x i he
    by_cases hx : x ∈ B
    · rw [show f x = some (e ⟨x,hx⟩) by simp [f,hx]] at he
      rw [← Option.some.inj he,e.symm_apply_apply]
    · simp [f,hx] at he
  · intro x
    by_cases hx : x ∈ B <;> simp [f,hx]

namespace Codec99
variable (E : Codec99 B p)

def mask (U : Finset V) (a : V → Option (Fin p)) (x : V) :=
  if x ∈ U then (univ : Finset (Option (Fin p))) else {a x}

def lift (s : V → C) (z : V → Option (Fin p)) (x : V) :=
  (z x).elim (s x) E.decode

theorem same (s : V → C) (z : V → Option (Fin p)) {x : V}
    (he : z x = E.encode (s x)) : E.lift s z x = s x := by
  unfold lift
  cases hz : z x with
  | none => rfl
  | some i => exact E.left _ i (he.symm.trans hz)

theorem read (s : V → C) (z : V → Option (Fin p)) (x : V)
    (he : z x = none ↔ E.encode (s x) = none) :
    E.encode (E.lift s z x) = z x := by
  unfold lift
  cases hz : z x with
  | none => exact he.mp hz
  | some i => exact E.right i


theorem start (s : G.State C) (U : Finset V) :
    Admissible G none (mask U (E.encode ∘ s.val)) (E.encode ∘ s.val) := by
  constructor
  · intro x hx y hy he
    cases hm : (E.encode ∘ s.val) x with
    | none => exact hx hm
    | some i =>
      exact s.property x y hy ((E.left _ i hm).symm.trans (E.left _ i (he.trans hm)))
  · intro x _
    simp only [mask]
    split <;> simp

end Codec99
end PaperB.Clear97
#print axioms PaperB.Clear97.codec99
#print axioms PaperB.Clear97.Codec99.same
#print axioms PaperB.Clear97.Codec99.read
#print axioms PaperB.Clear97.Codec99.start
