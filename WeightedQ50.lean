module
public import WitnessQ50

@[expose] public section

/-! Sum the restricted tests over all arrays at a given empirical table and then over tables. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 PoolA50 MatrixA50 ProfileA50 ScopeH50
namespace WeightedQ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m : ℕ}
  {X : Finset (Network V)} {ℓ u b a p g s t : ℝ} {r : Rows V C d} {D : Table C}
open CountA50 WitnessQ50 TailQ50 DenominatorN50 DiagonalQ50 ScatterQ50
open LawL50 (law z)

def cost (n d Q q k m : ℕ) (u p b ℓ s : ℝ) :=
  (volume n d m * exp (surcharge Q m q u)) *
    (2^n * exp (-(rate d q k s b * ((p-allowance ℓ)*n))))

variable (H : Data (Fintype.card V) d ℓ) (ht : Fintype.card V*d = 2*m) (hm : 0 < m)
    (hu : 0 ≤ u) (hq : 1 < B.card) (hs : 0 ≤ s) (hr : 0 ≤ rate d B.card k s b)
    (h : ∀ G ∈ X, event B σ d k u p b ℓ G)
include H ht hm hu hq hs hr h

lemma fixed (hd : Profile D m) (he : DiagonalQ50.heavy D m B u) (R : Finset (Rows V C d))
    (ha : ∀ r ∈ R, r ∈ arrays X σ d ∧ matrix σ r = D) :
    (∑ r ∈ R, (ways (matrix σ r):ℝ)) ≤
      cost (Fintype.card V) d (Fintype.card C) B.card k m u p b ℓ s := by
  have hq' : 0 < Fintype.card C := lt_trans (by decide : 0 < 1) (hq.trans_le (card_le_univ _))
  have hv : ∀ r ∈ R, (p-allowance ℓ)*Fintype.card V <
      RowsQ50.count B b (fun v => z D (σ v)) k r := by
    intro r hr
    have hp := WitnessQ50.bad H h (ha r hr).1
    rwa [(ha r hr).2] at hp
  unfold cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (RowsQ50.bound
    (z:=fun v => z D (σ v)) (fun _ => law D hq' _) hq hs hr R hv)
    (by unfold volume; positivity))
  rw [mul_sum]
  refine sum_le_sum fun r hR => ?_
  rw [MatrixA50.probability,(ha r hR).2]
  exact PriceQ50.price hd he hu hq hm ht

lemma sum :
    (∑ r ∈ arrays X σ d, (ways (matrix σ r):ℝ)) ≤
      (↑((2*m+1)^((Fintype.card C)^2):ℕ):ℝ)*
        cost (Fintype.card V) d (Fintype.card C) B.card k m u p b ℓ s := by
  have hv : ∀ r ∈ arrays X σ d, Profile (matrix σ r) m :=
    fun _ ha => valid (fun G hG => (h G hG).1) ht ha
  have hm' : ∀ r ∈ arrays X σ d, matrix σ r ∈ options C m :=
    fun _ ha => ProfileA50.mem (hv _ ha)
  rw [← sum_fiberwise_of_maps_to hm',← ProfileA50.size,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun D _ => ?_
  let R := (arrays X σ d).filter fun r => matrix σ r = D
  by_cases hw : R.Nonempty
  · obtain ⟨r,hR⟩ := hw
    obtain ⟨ha,he⟩ := mem_filter.mp hR
    have hd : Profile D m := he ▸ hv r ha
    have hf : DiagonalQ50.heavy D m B u := he ▸ WitnessQ50.heavy h ht ha
    exact fixed H ht hm hu hq hs hr h hd hf R (fun _ hR => mem_filter.mp hR)
  unfold R at hw
  rw [not_nonempty_iff_eq_empty.mp hw,sum_empty]
  unfold cost volume
  positivity

end WeightedQ50
#print axioms WeightedQ50.sum
