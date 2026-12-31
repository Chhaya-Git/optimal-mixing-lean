module
public import Sparse65

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Stable65
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Rows63 Pale61 Cut62
variable {a w u r ℓ m C₀ P R t j : ℝ}

def few (G : Network V) (P j : ℝ) :=
  ∀ X : Finset V, (X.card : ℝ) ≤ P →
    ∀ S : Finset V, 2 * count G S (S ∩ X) ≤ S.card*j

def lostMass (G N : Network V) (S : Finset V) (x : V) :=
  CutsC50.count G S x - CutsC50.count N S x

lemma sparse_lost (g : Directed G N D h) (hh₀ : 0 ≤ h) (S : Finset V) :
    ∑ x, lostMass G N S x ≤ 2*h*Fintype.card V := by
  let y := fun x => if x ∈ S then (1:ℝ) else 0
  have k (A : Network V) (x : V) : ∑ z ∈ A.nb x, y z = CutsC50.count A S x := by
    simp only [y,←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have e := loss g univ (y:=y) (by intro x; unfold y;split <;> simp)
    (by intro x; unfold y; split <;> simp)
  simp only [k,card_univ] at e
  have b : ∑ x, y x ≤ (Fintype.card V:ℝ) := by
    simp [y]
    exact card_le_univ _
  unfold lostMass
  rw [sum_sub_distrib]
  have hh := mul_le_mul_of_nonneg_left b hh₀
  linarith only [(abs_le.mp e).2,hh]

end Stable65
