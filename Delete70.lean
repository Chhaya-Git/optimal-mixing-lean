module
public import Sym70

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


lemma next (f : V → ℝ) (j : ℕ) :
    ∑ S ∈ powersetCard j univ, (∏ x ∈ S, f x) * ∑ y ∈ univ \ S, f y =
    poly f (j+1) * ((j:ℝ)+1) := by
  rw [link,poly,sum_mul]
  refine sum_congr rfl fun T ht => ?_
  rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2,Nat.cast_add,Nat.cast_one,mul_comm]

lemma constant (S : Finset V) (a : ℝ) (he : S.card = j) :
    (∑ _x ∈ univ \ S, a) = ↑(Fintype.card V-j)*a := by
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ S),card_univ,he]

theorem post (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a)
    (h : ∀ S : Finset V, S.card < p → Fintype.card V*a ≤ ∑ x ∈ univ \ S, f x) :
    (Nat.choose (Fintype.card V) p:ℝ)*a^p ≤ poly f p := by
  have hp (j : ℕ) (hj : j ≤ p) : poly (fun _ : V => a) j ≤ poly f j := by
    induction j with
    | zero => simp [poly]
    | succ j ih =>
      have gj : j < p := hj
      have hu (S : Finset V) (hs : S ∈ powersetCard j (univ (α:=V))) :
          ↑(Fintype.card V-j)*a ≤ ∑ x ∈ univ \ S, f x :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) ha)
          (h S ((mem_powersetCard.mp hs).2.symm ▸ gj))
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
      rw [← next,← next]
      refine le_trans (b:=poly (fun _ : V => a) j*(↑(Fintype.card V-j)*a)) ?_ ?_
      · rw [poly,sum_mul]
        exact le_of_eq (sum_congr rfl fun S hs => by rw [constant S a (mem_powersetCard.mp hs).2])
      refine le_trans (mul_le_mul_of_nonneg_right (ih gj.le) (by positivity)) ?_
      rw [poly,sum_mul]
      exact sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (hu S hs)
        (prod_nonneg (fun x _ => hf x))
  refine le_trans (le_of_eq ?_) (hp p le_rfl)
  unfold poly
  rw [← card_univ (α:=V),← card_powersetCard,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun S hs => by rw [prod_const,(mem_powersetCard.mp hs).2]
#print axioms post

end Moment70
