module
public import ActivityU50

@[expose] public section

/-! The weights in the comparison already pay for all length-two walks in the free graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Local56
namespace LocalU50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C]
  {x y v z : V} {G A : Network V} {L : V → Finset C} {ℓ K : ℝ}
open Locality45 Flags.Secant.Adaptive

theorem weight (H : Frame45.Frame G L ℓ K) (hs : ∀ x, G.nb x ⊆ A.nb x) :
    Next57.weightOK G (Feasible49.weight A G (Fintype.card C) ℓ) := by
  refine ⟨Feasible49.nonneg H A,?_⟩
  intro x y hy j hj _
  have hx : x ∈ A.nb y := (A.sym _ _).mp (hs x hy)
  have hy' : y ∈ A.nb j := (A.sym _ _).mp (hs y hj)
  have he : j ∈ Near48.ball A 2 x := mem_filter.mpr
    ⟨mem_univ _,step (step ((reach_zero A x x).mpr rfl) hx) hy'⟩
  exact le_of_eq (ite_eq_left he).symm

theorem free {U : Finset V} {h : ℕ} (H : Frame45.Frame A (fun _ => (univ : Finset C)) ℓ K)
    (hc : sparseClosed A.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ^2)
    (i : A.State C) {l : V → ℝ} (hl : ∀ v, l v ≤ 1/4) :
    let G := Pins50.free A U
    Next57.regular G (N G) ∧ Weight60.separated G (N G) ∧
    Next57.weightOK G (Moment50.weights A U (Fintype.card C) ℓ) ∧
    Trim59.Directed G (N G) (D G) 2 ∧
    ∀ x, ∀ y ∈ D G x, ∑ r ∈ G.nb y ∩ ball G x, l r ≤ 1 := by
  have hF := Pins50.frame A U i H hc hh
  exact ⟨regular _,separated _,weight hF (Pins50.sub A U),directed hF,activity hF hl⟩

end LocalU50
#print axioms LocalU50.weight
#print axioms LocalU50.free
