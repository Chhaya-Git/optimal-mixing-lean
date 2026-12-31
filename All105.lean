module
public import Outside105

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Clear97 Flags.Secant.Adaptive
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {d q h N : ℕ}
    {K : ℝ} {U : Finset V} {x : V}

def marginals105 (d : ℕ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  ∀ q, palette104 d q → ∀ α : ℝ, 0 < α → α ≤ 1/2000 →
    ∀ U : Finset V, sparseClosed G.nb ⌊α*ℓ⌋₊ Uᶜ →
      (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*ℓ^10) →
      ∀ (s : G.State (Fin q)) (x : V), x ∈ U → ∀ i : Fin q,
        (∀ y ∈ G.nb x, y ∉ U → i ≠ s.val y) →
        0 < ((G.fixed Uᶜ s).card:ℝ) ∧ (1/2:ℝ)^d / q ≤
          (((G.fixed Uᶜ s).filter (fun a => a.val x = i)).card:ℝ) / (G.fixed Uᶜ s).card

theorem marginals_of105 {c : ℝ} (E : Inputs104 G d N (width105 c)) (hg : long105 d G)
    (hscale : 10000 ≤ c) : marginals105 d G := by
  intro q hq
  rcases hq with ⟨hl,hu,ho|he⟩
  · have H : RangeF50.Range (Fintype.card V) d q (log d) :=
      ⟨E.prior.1.2.2.2.2.1,E.prior.1.2.2.2.2.2,by omega,hu,ho⟩
    by_cases hz : zone104 (Fintype.card V) d q (width105 c)
    · exact marginals_of104 E q hz
    intro α ha hb U hc hw s x hx i hi
    have hk := closed_cutoff99 E.size.large.min ha.le hb
    have hq' : RangeF50.Range (Fintype.card V) d (Fintype.card (Fin q)) (log d) := by
      rw [Fintype.card_fin]
      exact H
    have ht := High105.marginal E.prior.1 hq' (E.base q H).1 hc hk hw s x hx i hi
      (outside105 E hg hscale H hz hk)
    rw [Fintype.card_fin] at ht
    refine ⟨ht.1,ht.2.trans (le_of_eq ?_)⟩
    congr 3
    ext a
    simp
  exact marginals_of101_wide E.prior E.size.large q he

end PaperB.Redraw93
#print axioms PaperB.Redraw93.marginals_of105
