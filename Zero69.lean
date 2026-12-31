module
public import Tiny69

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Mean69
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}
open Next57
variable {D : Finset V} {w : V} {F : Space i t → V → ℝ}
    {R δ W : ℝ}
open Raise58
variable {N : Network V} {B : Space i t → Prop} {φ : Space i t → ℝ} {A : V → Finset V}
open Smooth68
variable {d u H J₀ : ℝ}

open Free45
variable {X I : Finset V} {t' : LState (cut G X) S} {j : Space i t'}
variable {ℓ T p r₀ u' a v : ℝ}

def Miss (G : Network V) (d L v a : ℝ) :=
  ∀ y : V → ℝ, (∀ x, 0 ≤ y x) → (∀ x, y x ≤ L) → v ≤ average d y →
    ∑ x, exp (-∑ z ∈ G.nb x, y z) ≤ a

lemma exceptions {f g : V → ℝ} (hu : ∀ x, f x ≤ L) (hp : ∀ x, 0 ≤ g x)
    (hh : ∀ x ∉ X, f x ≤ g x) :
    ∑ x, f x ≤ ∑ x, g x + X.card*L := by
  have he : ∑ x ∈ X, f x ≤ X.card*L := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun x _ => hu x
  rw [←sum_sdiff (subset_univ X)]
  exact add_le_add ((sum_le_sum fun x hx => hh x (mem_sdiff.mp hx).2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hp x))) he

def zero (X : Finset V) (f : V → ℝ) (x : V) := if x ∈ X then 0 else f x

lemma zero_row (hx : x ∉ X) :
    (∑ y ∈ G.nb x, zero X (fun z => single b z j) y) = row b x j := by
  have h : (cut G X).nb x ⊆ G.nb x := fun _ hy => ((mem_cut G).mp hy).2.2
  rw [←sum_subset h (by
    intro y hy h'
    exact ite_eq_left (Classical.byContradiction fun he =>
      h' ((mem_cut G).mpr ⟨hx,he,hy⟩)))]
  exact sum_congr rfl fun y hy => ite_eq_right ((mem_cut G).mp hy).2.1

end Mean69
