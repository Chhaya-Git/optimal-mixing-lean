module
public import Event142

@[expose] public section

/-! A function of one site has zero conditional variance at every
other site. At that site, orthogonal projection bounds the cost. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Flags Flags.Secant

theorem local143 {V : Type} [Fintype V] {G : Network V} {q : ℕ}
    (v : V) (f : G.State (Fin q) → ℝ)
    (hf : ∀ s t : G.State (Fin q), s.val v = t.val v → f s = f t) :
    (∑ x, ∑ i, G.uniform i * (f i - G.draw x f i)^2) ≤ mass G.uniform f := by
  rw [Fintype.sum_eq_single v]
  · have he := Walk.projection G.uniform_pos (G.siteLaw (Fin q) 0 v) f
    have hi := Chain.mass_nn G.uniform G.uniform_pos ((G.siteLaw (Fin q) 0 v).avg G.uniform f)
    simp only [G.avg_draw] at he
    exact le_trans (le_add_of_nonneg_left hi) he.le
  intro x hx
  have he (s : G.State (Fin q)) : G.draw x f s = f s := by
    rw [←G.avg_draw 0]
    exact (G.siteLaw (Fin q) 0 x).fixed G.uniform G.uniform_pos f
      (fun i j h => hf i j (G.agree h hx.symm)) s
  simp [he]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.local143
