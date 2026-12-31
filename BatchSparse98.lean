module
public import BatchClosure98
public import BatchBudget98

@[expose] public section

open scoped Classical
namespace PaperB.Clear97
open Finset Real

variable {V : Type*} [Fintype V] {G : Network V} {d B : ℕ} {ℓ : ℝ}

/-- The small-set event provides the average-degree hypothesis of
greedy_sum on every subset of a batch of size at most n/d³. -/
theorem sparse_all98 (hs : SparseM50.small 4 (1/(d:ℝ)^3) G) {W : Finset V}
    (hw : (W.card:ℝ) ≤ Fintype.card V/(d:ℝ)^3) :
    ∀ U ⊆ W, U.Nonempty → ∑ x ∈ U, (G.nb x ∩ U).card < 4*U.card := by
  intro U hu hne
  apply hs U _ hne
  rw [mul_one_div]
  exact (Nat.cast_le.mpr (card_le_card hu)).trans hw

theorem batch_sparse98 (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hs : SparseM50.small 4 (1/(d:ℝ)^3) G) (hB : (B:ℝ) ≤ 4*65*ℓ)
    (J R S : Finset V) (arrows : V → Finset V) (rank : V → ℕ)
    (hJ : J ⊆ S) (hR : R ⊆ S)
    (hj : (J.card:ℝ) ≤ Fintype.card V/(d:ℝ)^6)
    (hr : (R.card:ℝ) ≤ Fintype.card V/(d:ℝ)^9)
    (hinside : ∀ x ∈ S, arrows x ⊆ S) (hserial : ∀ x ∈ R, rank x = 12)
    (hrest : ∀ x ∈ S, x ∉ R → rank x < 12)
    (hdown : ∀ x ∈ S, x ∉ R → ∀ y ∈ arrows x, y ∉ R → rank y < rank x)
    (hearly : ∀ x ∈ S, rank x ≤ 1 → (arrows x).card ≤ d)
    (hlate : ∀ x ∈ S, 1 < rank x → (arrows x).card ≤ B) :
    ∃ W : Finset V, J ⊆ W ∧ W ⊆ S ∧ (∀ x ∈ W, arrows x ⊆ W) ∧
      ∀ U ⊆ W, U.Nonempty → ∑ x ∈ U, (G.nb x ∩ U).card < 4*U.card := by
  obtain ⟨W,hw,hw',hc,hsize⟩ := batch_closure J R S arrows rank 10 B d
    hJ hR hinside hserial hrest hdown hearly hlate
  refine ⟨W,hw,hw',hc,sparse_all98 hs ?_⟩
  have hcast : (W.card:ℝ) ≤ ((J.card:ℝ)+R.card)*(1+(B:ℝ))^11*(1+(d:ℝ))^2 := by
    exact_mod_cast hsize
  refine hcast.trans (le_trans ?_ (batch_budget98 hd hl (Nat.cast_nonneg _) hj hr))
  gcongr

end PaperB.Clear97
#print axioms PaperB.Clear97.sparse_all98
#print axioms PaperB.Clear97.batch_sparse98
