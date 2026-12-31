module
public import SignSpatial103

@[expose] public section

/-! Deleting the pins cannot increase the surplus edge count. In the
signed comparison, the free weights need only be nonnegative and pay
for walks of length two. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Local56 LocalU50
namespace SignGeo103
set_option maxHeartbeats 1600000
variable {V : Type*} {G A : Network V}
open Inherit45

lemma bounded {k : ℕ} (H : GeometryG50.bounded A k) (hs : ∀ v, G.nb v ⊆ A.nb v) :
    GeometryG50.bounded G k := by
  intro x
  have h₁ := Inherit45.lost A G x
  have h₂ := card_sdiff_add_card_eq_card (ball_mono hs x)
  have h₃ := card_sdiff_add_card_eq_card (edges_mono hs x)
  have h₄ := H x
  omega

open Locality45
theorem weight [Fintype V] {q : ℕ} {ℓ : ℝ}
    (hw : ∀ x y, 0 ≤ Feasible49.weight A G q ℓ x y) (hs : ∀ x, G.nb x ⊆ A.nb x) :
    Next57.weightOK G (Feasible49.weight A G q ℓ) := by
  refine ⟨hw,?_⟩
  intro x y hy j hj _
  have hx : x ∈ A.nb y := (A.sym _ _).mp (hs x hy)
  have hy' : y ∈ A.nb j := (A.sym _ _).mp (hs y hj)
  have he : j ∈ Near48.ball A 2 x := mem_filter.mpr
    ⟨mem_univ _,step (step ((reach_zero A x x).mpr rfl) hx) hy'⟩
  exact le_of_eq (ite_eq_left he).symm

theorem free [Fintype V] {U : Finset V} {q : ℕ} {ℓ : ℝ}
    (H : GeometryG50.bounded A 5) (hs : GeometryG50.simple A)
    (hw : ∀ x y, 0 ≤ Moment50.weights A U q ℓ x y)
    {l : V → ℝ} (hl : ∀ v, l v ≤ 1/4) :
    let G := Pins50.free A U
    Next57.regular G (N G) ∧ Weight60.separated G (N G) ∧
    Next57.weightOK G (Moment50.weights A U q ℓ) ∧
    Trim59.Directed G (N G) (D G) 10 ∧
    ∀ x, ∀ y ∈ D G x, ∑ r ∈ G.nb y ∩ ball G x, l r ≤ 1 :=
  ⟨regular _,separated _,SignGeo103.weight hw (Pins50.sub A U),
    five (bounded H (Pins50.sub A U)),activity_sub hs (Pins50.sub A U) hl⟩

end SignGeo103
#print axioms SignGeo103.bounded
#print axioms SignGeo103.weight
#print axioms SignGeo103.free
