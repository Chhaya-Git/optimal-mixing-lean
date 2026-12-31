module
public import TailX50

@[expose] public section

/-! Violating pairs have small total size by the spectral bound and exceed the density threshold by small-set sparsity. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50 ExtraI50
namespace ReduceX50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D F : Links V}
  {x y : V} {d n m : ℕ} {ℓ p a b u t : ℝ}
open TailX50

lemma algebra (H : Data n d ℓ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 5/4*((d:ℝ)/n)*a*b+1024*ℓ*(a+b) < t)
    (hs : (t-(d:ℝ)/n*a*b)^2 ≤ 100*d*a*b) : 64*(a+b) ≤ n := by
  let μ := (d:ℝ)/n*a*b
  have hn := H.hn
  have hd := H.hd
  have hp := H.hℓ
  have hm : 0 ≤ μ := by unfold μ; positivity
  have he : (n:ℝ)*μ = d*a*b := by unfold μ; field_simp
  have hu : μ + 1024*ℓ*(a+b) < t := by unfold μ at *; linarith
  have hl : μ/4 ≤ t-μ := by
    unfold μ
    linarith only [ht,show 0 ≤ ℓ*(a+b) by positivity]
  have hv : 0 < t-μ := by linarith only [hu,show 0 ≤ ℓ*(a+b) by positivity]
  have hw : t-μ ≤ 400*n := by
    apply le_of_mul_le_mul_right _ hv
    change (t-μ)^2 ≤ _ at hs
    linarith only [hs,he,mul_le_mul_of_nonneg_left hl hn.le]
  linarith only [hw,hu,mul_le_mul_of_nonneg_right H.hl (add_nonneg ha hb),ha,hb]

omit [Fintype V] in
lemma incid (G : Network V) (A B : Finset V) : edges G A B ≤ G.incid (A ∪ B) := by
  rw [Network.incid,Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg subset_union_right
    (fun _ _ _ => Nat.cast_nonneg _))
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card (inter_subset_inter
    (Subset.refl _) subset_union_left))

lemma range (H : Data (Fintype.card V) d ℓ) (hs : Centred45.residual G d)
    (hu : SparseM50.small 4 (1/(d:ℝ)^3) G) (he : high A B d ℓ G) :
    64*(A.card+B.card) ≤ Fintype.card V ∧
    (Fintype.card V:ℝ)/(d:ℝ)^3 ≤ A.card+(B.card:ℝ) := by
  constructor
  · exact_mod_cast algebra H (by positivity) (by positivity) he (SpectralP50.pairing hs A B)
  by_contra! hf
  have hh : (((A ∪ B).card):ℝ) ≤ A.card+(B.card:ℝ) := by exact_mod_cast card_union_le A B
  have hu' : G.incid (A ∪ B) ≤ 4*(A ∪ B).card := by
    by_cases hn : (A ∪ B).Nonempty
    · exact (hu _ (by rw [one_div,← div_eq_mul_inv];exact hh.trans hf.le) hn).le
    simp [not_nonempty_iff_eq_empty.mp hn,Network.incid]
  have ht : (G.incid (A ∪ B):ℝ) ≤ 4*(↑(A ∪ B).card:ℝ) := by exact_mod_cast hu'
  unfold high level at he
  linarith only [he,incid G A B,ht,hh,
    mul_le_mul_of_nonneg_right H.hl (show 0 ≤ A.card+(B.card:ℝ) by positivity),
    show 0 ≤ A.card+(B.card:ℝ) by positivity,
    show 0 ≤ ((d:ℝ)/Fintype.card V)*A.card*B.card by positivity]

end ReduceX50
#print axioms ReduceX50.range
