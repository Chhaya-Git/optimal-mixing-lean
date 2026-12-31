module
public import BellN50

@[expose] public section

/-! Use maximality of the regular slice to control a weighted sum over the whole fixed-size layer. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace PartitionN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

open BellN50

def score (d : ℕ) (f : V → ℕ) := ∏ v, point d (f v)

lemma positive (d : ℕ) (f : V → ℕ) : 0 ≤ score d f :=
  prod_nonneg fun _ _ => (exp_pos _).le

lemma total (V : Type*) [Fintype V] (m : ℕ) (hd : 0 < d) :
    (∑ f ∈ profiles V m, score d f) ≤ (4*exp 1*√d)^Fintype.card V := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (CountY50.subset (V:=V) (m:=m))
    (fun f _ _ => positive d f)) ?_
  unfold score
  rw [← prod_univ_sum _ (fun _ : V => point d),prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (BellN50.sum hd _) _

lemma upper (hd : 0 < d) (hm : Fintype.card V*d = 2*m) :
    (∑ D ∈ layer V m, score d (deg D)) ≤
      (regular V d).card * (4*exp 1*√d)^Fintype.card V := by
  have hs : ∀ D ∈ layer V m, deg D ∈ profiles V m := fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (total V m hd) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun f hf => ?_
  have hu : (layer V m).filter (fun D => deg D = f) ⊆ slice f := by
    intro D hD
    obtain ⟨hD,he⟩ := mem_filter.mp hD
    exact SliceY50.mem.mpr ⟨(mem_powersetCard.mp hD).1,he⟩
  have ht := (card_le_card hu).trans
    (SliceY50.maximal ((CountY50.total hf).trans hm.symm))
  rw [sum_congr rfl (g:=fun _ => score d f)
    (fun _ h => congrArg _ (mem_filter.mp h).2),sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (positive _ _)

end PartitionN50
#print axioms PartitionN50.upper
