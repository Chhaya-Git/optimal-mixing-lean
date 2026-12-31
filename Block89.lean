module
public import Histogram89

@[expose] public section

/-! A source class contributes one histogram cost for all its stubs.
The independent expectation factors into one test per vertex. -/

noncomputable section
open scoped Classical
open Finset Real
namespace PaperB.Penalty87

open HistBE50 ModeBE50

variable {V I : Type*} [Fintype V] [Fintype I] {d : ℕ} {f : I → ℕ}

/-- Group independent stubs into rows of length d. Each vertex can use
a different test on its own row. -/
theorem iid_vertex_product (p : I → ℝ) (F : V → (Fin d → I) → ℝ) :
    DrawO50.E p (fun g : V × Fin d → I =>
      ∏ v, F v (fun j => g (v,j))) =
      ∏ v, DrawO50.E p (F v) := by
  have eL : DrawO50.E p (fun g : V × Fin d → I => ∏ v, F v (fun j => g (v,j))) =
      ∑ g : V × Fin d → I, DrawO50.weight p g * ∏ v, F v (fun j => g (v,j)) := by
    unfold DrawO50.E
    congr 2
    exact Subsingleton.elim _ _
  rw [eL, ← Equiv.sum_comp (Equiv.curry V (Fin d) I).symm]
  let W := fun v (w : Fin d → I) => DrawO50.weight p w * F v w
  have he (w : V → Fin d → I) :
      DrawO50.weight p ((Equiv.curry V (Fin d) I).symm w) *
        (∏ v, F v (fun j => (Equiv.curry V (Fin d) I).symm w (v,j))) =
      ∏ v, W v (w v) := by
    unfold W
    rw [prod_mul_distrib, DrawO50.weight, Fintype.prod_prod_type]
    rfl
  simp only [he]
  rw [DrawO50.factor W]
  unfold DrawO50.E
  exact prod_congr rfl fun _ _ => sum_congr (by ext; simp) fun _ _ => rfl

/-- Average the product of arbitrary nonnegative vertex tests on a
single prescribed histogram, with one price for the entire class. -/
theorem histogram_vertex_upper
    (hf : ∑ i, f i = Fintype.card (V × Fin d))
    (hn : 0 < Fintype.card (V × Fin d))
    (F : V → (Fin d → I) → ℝ) (hF : ∀ v w, 0 ≤ F v w) :
    (∑ g ∈ slice (V × Fin d) f, ∏ v, F v (fun j => g (v,j))) /
      (slice (V × Fin d) f).card ≤
      exp (price I (Fintype.card (V × Fin d))) *
        ∏ v, DrawO50.E (empirical f (Fintype.card (V × Fin d))) (F v) := by
  rw [← iid_vertex_product]
  exact histogram_expect_upper hf hn _ (fun g => prod_nonneg fun v _ => hF v _)

/-- Bound the fraction of words in a prescribed histogram passing
a test which forces the vertex product to exceed a positive threshold. -/
theorem histogram_vertex_event_upper
    (hf : ∑ i, f i = Fintype.card (V × Fin d))
    (hn : 0 < Fintype.card (V × Fin d))
    (F : V → (Fin d → I) → ℝ) (hF : ∀ v w, 0 ≤ F v w)
    (P : (V × Fin d → I) → Prop) {a : ℝ} (ha : 0 < a)
    (hP : ∀ g, freq g = f → P g → a ≤ ∏ v, F v (fun j => g (v,j))) :
    (((slice (V × Fin d) f).filter P).card : ℝ) / (slice (V × Fin d) f).card ≤
      exp (price I (Fintype.card (V × Fin d))) *
        (∏ v, DrawO50.E (empirical f (Fintype.card (V × Fin d))) (F v)) / a := by
  rw [← iid_vertex_product]
  exact histogram_event_upper hf hn _ (fun g => prod_nonneg fun v _ => hF v _) P ha hP

end PaperB.Penalty87

#print axioms PaperB.Penalty87.iid_vertex_product
#print axioms PaperB.Penalty87.histogram_vertex_upper
#print axioms PaperB.Penalty87.histogram_vertex_event_upper
