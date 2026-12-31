module
public import Tangent70

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Moment70
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Rare44 ScopeH50 CutsC50 GraphY50 EdgesT50
open CompareZ50 MultiplicityP50
variable {G : Network V} {A B S T : Finset V} {D : Links V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}


lemma discard (hc : CutsC50.Lower G ℓ 1024) (hl : 0 ≤ L)
    (hk : 0 < (T.card:ℝ)) (hb : 32*1024*ℓ*Fintype.card V < exp ℓ*T.card)
    (hg : 3*Fintype.card V*u ≤ 2*exp ℓ*T.card)
    (hx : S.card ≤ p) :
    ∑ x ∈ S, response G L T x ≤
      32*1024*ℓ*Fintype.card V/exp ℓ + p*exp (-L*u) := by
  let D := small G ℓ T
  have hD : (D.card:ℝ) ≤ 32*1024*ℓ*Fintype.card V/exp ℓ :=
    (le_div_iff₀' (exp_pos ℓ)).mpr (CutsC50.few hc hb hk)
  let J := S ∩ D
  have hsub : J ⊆ S := inter_subset_left
  have h' : (J.card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
  have he : ((S \ J).card:ℝ) ≤ p := Nat.cast_le.mpr ((card_le_card sdiff_subset).trans hx)
  rw [← sum_sdiff hsub,add_comm]
  apply add_le_add
  · refine le_trans ?_ (h'.trans hD)
    rw [←mul_one (J.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun x _ => exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun x hx' => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hl))
  have hh := mem_sdiff.mp hx'
  have e : x ∉ D := fun h => hh.2 (mem_inter.mpr ⟨hh.1,h⟩)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  exact le_of_mul_le_mul_left (le_trans hg (le_of_not_gt (fun h =>
    e (mem_filter.mpr ⟨mem_univ _,h⟩)))) (by positivity)
#print axioms discard

end Moment70
