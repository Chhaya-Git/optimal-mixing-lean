module
public import BatchSparse98
public import Pool97

@[expose] public section

open scoped Classical
namespace PaperB.Clear97
open Finset Real Redraw93

/-- Close a batch of vertices under their original colour blockers,
choose a proper candidate assignment, then realise it in deletion order. -/
theorem batch_path98 {V C : Type*} [Fintype V] [DecidableEq C] {G : Network V}
    {blank b : C} {A : V → Finset C} {s : V → C} {S R J : Finset V} {d B : ℕ} {ℓ : ℝ}
    (hr : ∀ x, (G.nb x).card = d) (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hs : SparseM50.small 4 (1/(d:ℝ)^3) G) (hB : (B:ℝ) ≤ 4*65*ℓ)
    (hJ : J ⊆ S) (hR : R ⊆ S)
    (hj : (J.card:ℝ) ≤ Fintype.card V/(d:ℝ)^6)
    (hrem : (R.card:ℝ) ≤ Fintype.card V/(d:ℝ)^9)
    (ha : Admissible G blank A s) (hlive : ∀ x ∈ S, s x ≠ blank)
    (L : V → Finset C) (r rank : V → ℕ)
    (hg : ∀ x ∈ S, suitable blank b A 4 x (L x))
    (hb : ∀ x ∈ S, ∀ y ∈ blockers G s x (L x), y ∈ S ∧ r y < r x)
    (hserial : ∀ x ∈ R, rank x = 12)
    (hrest : ∀ x ∈ S, x ∉ R → rank x < 12)
    (hdown : ∀ x ∈ S, x ∉ R → ∀ y ∈ blockers G s x (L x), y ∉ R → rank y < rank x)
    (hlate : ∀ x ∈ S, 1 < rank x → (blockers G s x (L x)).card ≤ B) :
    ∃ W v, J ⊆ W ∧ W ⊆ S ∧ Reach G blank A s v ∧
      (∀ x ∈ W, v x ≠ b) ∧ (∀ x ∉ W, v x = s x) := by
  let _ : Nonempty C := ⟨b⟩
  let arrows := fun x => blockers G s x (L x)
  have hinside : ∀ x ∈ S, arrows x ⊆ S := fun x hx y hy => (hb x hx y hy).1
  have hearly : ∀ x ∈ S, rank x ≤ 1 → (arrows x).card ≤ d :=
    fun x _ _ => (card_le_card (filter_subset _ (G.nb x))).trans_eq (hr x)
  obtain ⟨W,hi,hw,hcl,hdeg⟩ := batch_sparse98 hd hl hs hB J R S arrows rank
    hJ hR hj hrem hinside hserial hrest hdown hearly hlate
  obtain ⟨f,hf,hproper⟩ := greedy_sum G W L (fun x hx => (hg x (hw hx)).1) hdeg
  have horder : Order G blank A s f W r := by
    refine ⟨fun x hx => hlive x (hw hx),?_,?_,hproper,?_⟩
    · intro x hx he
      exact (hg x (hw hx)).2.2.1 (he ▸ hf x hx)
    · exact fun x hx => (hg x (hw hx)).2.1 (hf x hx)
    · intro x hx y hy he
      have ho : y ∈ arrows x := mem_filter.mpr ⟨hy,he.symm ▸ hf x hx⟩
      exact ⟨hcl x hx ho,(hb x (hw hx) y ho).2⟩
  refine ⟨W,patch s f W,hi,hw,horder.path ha,?_,fun _ hx => ite_eq_right hx⟩
  intro x hx he
  rw [patch,ite_eq_left hx] at he
  exact (hg x (hw hx)).2.2.2 (he ▸ hf x hx)

end PaperB.Clear97
#print axioms PaperB.Clear97.batch_path98
