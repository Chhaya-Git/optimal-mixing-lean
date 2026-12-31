module
public import Cube65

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
theorem sparse_edges {A : Network V} (e : ∀ x, G.nb x ⊆ A.nb x) (ht : 0 ≤ t)
    (h : ∀ S : Finset V, 2*count A S (S ∩ X) ≤ S.card*t) :
    ∃ D : V → Finset V, Directed G (cut G X) D t := by
  have l (S : Finset V) (hS : S.Nonempty) :
      ∃ x ∈ S, ((lost G X S x).card:ℝ) ≤ t := by
    by_contra! k
    have b := sum_lt_sum_of_nonempty hS k
    rw [sum_const,nsmul_eq_mul] at b
    have c : count G S (S ∩ X) ≤ count A S (S ∩ X) :=
      sum_le_sum fun x _ => Nat.cast_le.mpr
        (card_le_card (inter_subset_inter (e x) (Subset.refl _)))
    linarith only [b,c,h S,loss_count G X S]
  obtain ⟨D,k⟩ := greedy ht l univ
  refine ⟨D,fun x y hy => (mem_lost.mp (k.sub x hy)).1, k.cap,
    fun x y hy => ((mem_cut G).mp hy).2.2, ?_⟩
  intro x y hy
  by_cases a : x ∈ X ∨ y ∈ X
  · have e := k.full x (mem_univ x) y (mem_lost.mpr ⟨hy,mem_univ y,a⟩)
    have b : y ∉ (cut G X).nb x := fun f => a.elim ((mem_cut G).mp f).1 ((mem_cut G).mp f).2.1
    by_cases g : x ∈ D y
    · simp [b,g,show y ∉ D x from fun f => e.mp f g]
    simp [b,g,e.mpr g]
  have b : y ∈ (cut G X).nb x := (mem_cut G).mpr
    ⟨(not_or.mp a).1,(not_or.mp a).2,hy⟩
  have d : y ∉ D x := fun e => a (mem_lost.mp (k.sub x e)).2.2
  have f : x ∉ D y := fun e => a (or_comm.mp (mem_lost.mp (k.sub y e)).2.2)
  simp [b,d,f]

end Stable65
