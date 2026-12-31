module
public import Slots90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset SlotsBF50 HistBE50
variable {V I : Type*} [Fintype V] [Fintype I]
    (d m : ℕ) (t : V → I)
    (F : ∀ z, (Positions d t z → I) → ℝ)

private theorem weighted_self {X A : Type*} [Fintype X] [Fintype A]
    (h : X → A) (f : (X → A) → ℝ) (inst : Fintype (Equiv.Perm X)) :
    (∑ e ∈ @univ (Equiv.Perm X) inst, f (h ∘ e)) / (@Fintype.card _ inst : ℝ) =
      (∑ g ∈ slice X (freq h), f g) / (slice X (freq h)).card := by
  refine Eq.trans ?_ (weighted_fraction h f (Equiv.refl X))
  congr 1
  · exact sum_congr (by ext; simp) (fun _ _ => rfl)
  · congr 2
    exact Subsingleton.elim _ _

def scoreAvg (z : V) (h : I → ℕ) :=
  (∑ g ∈ slice (Positions d t z) h, F z g) / (slice (Positions d t z) h).card

/-- Exact factorisation in a uniform random deal conditional on its
word of source types. This includes repeated edges and loops. -/
theorem fibre_product (e : Deals V d m) (J : Finset I) (rep : I → V)
    (hre : ∀ i ∈ J, t (rep i) = i) :
    let Z := fibre d m t (t ∘ source e)
    (∑ u ∈ Z, ∏ i ∈ J, F (rep i) (observed d m t (rep i) u)) =
      Z.card * ∏ i ∈ J, scoreAvg d t F (rep i) (freq (observed d m t (rep i) e)) := by
  intro Z
  refine average_product Z J (fun i u => F (rep i) (observed d m t (rep i) u))
    (fun i => scoreAvg d t F (rep i) (freq (observed d m t (rep i) e))) ?_
  intro i hi U hu hni
  refine average_one Z (reshuffle d m t (rep i)) _ _ _ ?_ ?_ ?_
  · intro P u
    simp only [Z,fibre_mem,same_word]
  · intro P u
    apply prod_congr rfl
    intro j hj
    have hne : t (rep j) ≠ t (rep i) := by
      rw [hre j (hu hj),hre i hi]
      exact fun h => hni (h ▸ hj)
    rw [observed_outside d m t (rep i) P u (rep j) hne]
  · intro u hu'
    have he := same_hist d m t e u ((fibre_mem d m t _ _).mp hu') (rep i)
    unfold scoreAvg
    rw [← he]
    simp only [observed_inside]
    exact weighted_self (observed d m t (rep i) u) (F (rep i)) inferInstance

end PaperB.Penalty87
#print axioms PaperB.Penalty87.fibre_product
