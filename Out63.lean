module
public import Greedy63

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

theorem remove_edges (c : Cuts G r R) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hX : (X.card : ℝ) ≤ 2*P) (ht : 0 ≤ t) (h : 2*(3*r*P+2*R) ≤ t) :
    ∃ D : V → Finset V, Directed G (cut G X) D t := by
  obtain ⟨D,k⟩ := greedy ht (light_site c hr hR hX h) univ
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
#print axioms remove_edges

end Rows63
