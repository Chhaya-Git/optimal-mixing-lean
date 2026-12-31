module
public import CountY50

@[expose] public section

/-! The proportion of regular graphs inside the prescribed
edge count is at least the reciprocal of the profile bound. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace LayerY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 DegreeY50 SliceY50 CountY50 PatternY50

lemma bound (h : Fintype.card V*d = 2*m) :
    (layer V m).card ≤ (profiles V m).card * (regular V d).card := by
  have ht : layer V m ⊆ (profiles V m).biUnion slice := by
    intro D hD
    exact mem_biUnion.mpr ⟨deg D,mem_image_of_mem _ hD,
      SliceY50.mem.mpr ⟨(mem_powersetCard.mp hD).1,rfl⟩⟩
  refine ((card_le_card ht).trans card_biUnion_le).trans ?_
  have he := sum_le_sum (s:=profiles V m) fun _ hf =>
    SliceY50.maximal ((CountY50.total hf).trans h.symm)
  simpa using he

theorem count (hd : 0 < d) (h : Fintype.card V*d = 2*m) :
    (((GraphY50.all V).card.choose m):ℝ) ≤ exp (Fintype.card V) *
      ((d:ℝ)+1)^Fintype.card V * (regular V d).card := by
  have ht := bound h
  rw [layer,card_powersetCard] at ht
  exact le_trans (by exact_mod_cast ht) (mul_le_mul_of_nonneg_right (CountY50.count hd h)
    (Nat.cast_nonneg _))

lemma weighted (h : Fintype.card V*d = 2*m) {X : Finset (Links V)} (hx : X ⊆ regular V d)
    (p : ℝ) : (∑ D ∈ X, weight p (GraphY50.all V).card D.card) =
      X.card * weight p (GraphY50.all V).card m := by
  refine (sum_congr (g:=fun _ => weight p (GraphY50.all V).card m) rfl ?_).trans
    (by rw [sum_const,nsmul_eq_mul])
  exact fun D hD => by rw [(mem_powersetCard.mp (SliceY50.subset h (hx hD))).2]

end LayerY50
#print axioms LayerY50.count
#print axioms LayerY50.weighted
