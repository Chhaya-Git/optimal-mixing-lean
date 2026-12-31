module
public import ReachBB50

@[expose] public section

/-! Recolouring a prescribed set along a path with a known assignment. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
open Flags.Secant.Adaptive Relation
namespace SetBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
omit [Fintype V]

def patch (Y : Finset V) (s : G.State C) (τ : V → C) (x : V) :=
  if x ∈ Y then τ x else s.val x

variable {τ : V → C}

omit [Fintype C] in
lemma proper (ht : PartialZ50.proper G Y τ)
    (hf : ∀ x ∈ Y, ∀ y ∈ G.nb x, y ∉ Y → s.val y ≠ τ x) :
    G.proper (patch Y s τ) := by
  intro x y hy
  by_cases hx : x ∈ Y <;> by_cases hz : y ∈ Y <;>
    simp only [patch,hx,hz,↓reduceIte]
  · exact ht x hx y hy hz
  · exact (hf x hx y hy hz).symm
  · exact hf y hz x ((G.sym _ _).mp hy) hx
  exact s.property x y hy

theorem path (hy : Y ⊆ U) (ht : PartialZ50.proper G Y τ)
    (hf : ∀ x ∈ Y, ∀ y ∈ G.nb x, y ∉ Y → s.val y ≠ τ x)
    (first : ∀ T ⊆ Y, T.Nonempty → ∃ x ∈ T, ∀ y ∈ G.nb x, y ∈ T → s.val y ≠ τ x) :
    ∃ t, ReflTransGen (G.move U) s t ∧ (∀ x ∈ Y, t.val x = τ x) ∧
      ∀ x ∉ Y, t.val x = s.val x := by
  let t : G.State C := ⟨patch Y s τ,proper ht hf⟩
  have he : ∀ x ∈ Y, t.val x = τ x := fun _ hx => ite_eq_left hx
  have ho : ∀ x ∉ Y, t.val x = s.val x := fun _ hx => ite_eq_right hx
  refine ⟨t,ReachBB50.path hy (fun _ h => (ho _ h).symm) ?_,he,ho⟩
  intro T hT hn
  obtain ⟨x,hx,h⟩ := first T hT hn
  exact ⟨x,hx,by rw [he x (hT hx)];exact h⟩

end SetBB50
#print axioms SetBB50.path
