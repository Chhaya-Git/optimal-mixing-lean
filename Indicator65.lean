module
public import Dense65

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



lemma discrete (G : Network V) (S : Finset V) (s : Centred45.residual G d) :
    ∑ x, (CutsC50.count G S x - d/(Fintype.card V:ℝ)*S.card)^2 ≤ 100*d*S.card := by
  let y := fun x => if x ∈ S then (1:ℝ) else 0
  have k (x : V) : ∑ z ∈ G.nb x, y z = CutsC50.count G S x := by
    simp only [y,←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have u := s y
  have a : ∑ x, y x = (S.card:ℝ) := by simp [y]
  have b : ∑ x, y x ^2 = (S.card:ℝ) := by simp [y,ite_pow]
  simp only [a,b,k] at u
  exact u

lemma unchanged (S : Finset V) (hs : Disjoint S X) {x : V} (hx : x ∉ X) :
    CutsC50.count (cut G X) S x = CutsC50.count G S x := by
  unfold CutsC50.count
  have u : (cut G X).nb x ∩ S = G.nb x ∩ S := by
    ext y
    rw [mem_inter,mem_inter,mem_cut]
    exact ⟨fun h => ⟨h.1.2.2,h.2⟩,fun h => ⟨⟨hx,disjoint_left.mp hs h.2,h.1⟩,h.2⟩⟩
  rw [u]

end Stable65
