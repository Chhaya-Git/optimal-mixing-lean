module
public import Sets63

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows63
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61 Cut62
variable {a w u r ℓ m C₀ P : ℝ}
variable {R t : ℝ}

def lost (G : Network V) (X A : Finset V) (x : V) :=
  ((G.nb x ∩ A).filter fun y => x ∈ X ∨ y ∈ X)

omit [Fintype V] in
lemma mem_lost {x y : V} {A : Finset V} :
    y ∈ lost G X A x ↔ y ∈ G.nb x ∧ y ∈ A ∧ (x ∈ X ∨ y ∈ X) := by
  simp [lost,and_assoc]

omit [Fintype V] in
lemma loss_count (G : Network V) (X A : Finset V) :
    ∑ x ∈ A, ((lost G X A x).card : ℝ) ≤ 2*count G A (A ∩ X) := by
  let f := fun x => ((G.nb x ∩ A).card : ℝ)
  have e : ∑ x ∈ A, (if x ∈ X then f x else 0) = count G (A ∩ X) A := by
    rw [←sum_filter,show A.filter (· ∈ X) = A ∩ X by ext; simp]
    rfl
  rw [two_mul,symmetry G A (A ∩ X)] -- both terms change
  rw [←e]
  conv_rhs => rhs; rw [e,symmetry]
  unfold count
  rw [←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ X
  · rw [ite_eq_left hx]
    exact le_add_of_le_of_nonneg (by unfold lost f; gcongr;exact filter_subset _ _)
      (Nat.cast_nonneg _)
  · rw [ite_eq_right hx,zero_add]
    have : lost G X A x = G.nb x ∩ (A ∩ X) := by ext; simp [mem_lost,hx]
    rw [this]

lemma light_site (c : Cuts G r R) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hX : (X.card : ℝ) ≤ 2*P) (h : 2*(3*r*P+2*R) ≤ t) (A : Finset V) (hA : A.Nonempty) :
    ∃ x ∈ A, ((lost G X A x).card : ℝ) ≤ t := by
  by_contra! hx
  have e := sum_lt_sum_of_nonempty hA hx
  rw [sum_const,nsmul_eq_mul] at e
  linarith only [e,loss_count G X A,narrow_count c hr hR hX A,
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) A.card)]

end Rows63
