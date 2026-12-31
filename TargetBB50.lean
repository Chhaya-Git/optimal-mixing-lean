module
public import BoundaryBB50

@[expose] public section

/-! Construct a common target for a prescribed fibre from any ambient colouring using at most three quarters of the palette. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace TargetBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
open BoundaryBB50

def Small (G : Network V) (C : Type*) [Fintype C] :=
  ∃ (A : Finset C) (t : G.State C), 4*A.card ≤ 3*Fintype.card C ∧ ∀ x, t.val x ∈ A

omit [Fintype C] in
lemma mixed (ht : ∀ x, t.val x ∈ A)
    (hσ : PartialZ50.proper G (boundary G U) σ)
    (hl : ∀ x ∈ boundary G U, σ x ∈ legal G Uᶜ s.val (B \ A) x) :
    PartialZ50.proper G U (SetBB50.patch (boundary G U) t σ) := by
  have he : ∀ x ∈ boundary G U, ∀ y, σ x ≠ t.val y := by
    intro x hx y hz
    exact (mem_sdiff.mp (PartialZ50.mem.mp (hl x hx)).1).2 (hz.symm ▸ ht y)
  intro x _ y hy _
  by_cases hx : x ∈ boundary G U <;> by_cases hz : y ∈ boundary G U <;>
    simp only [SetBB50.patch,hx,hz,↓reduceIte]
  · exact hσ x hx y hy hz
  · exact he x hx y
  · exact (he y hz x).symm
  exact t.property x y hy

theorem target (H : Conditions G C d ℓ) (hc : sparseClosed G.nb h Uᶜ)
    (hh : h+4 ≤ threshold ℓ)
    (hs : (Uᶜ.card:ℝ) ≤ Fintype.card V * DensityM50.fraction d ℓ)
    (small : Small G C) (s : G.State C) :
    ∃ (B : Finset C) (a : G.State C), 5*B.card ≤ 4*Fintype.card C ∧
      (∀ x ∈ U, a.val x ∈ B) ∧ G.pin U s = G.pin U a := by
  obtain ⟨A,t,ha,ht⟩ := small
  obtain ⟨B,hB,hc',he⟩ := enlarge ha
  obtain ⟨σ,hσ,hl⟩ := BoundaryBB50.greedy H hc hh hs he s
  let τ := SetBB50.patch (boundary G U) t σ
  have ho : ∀ x ∈ U, ∀ y ∈ G.nb x, y ∉ U → s.val y ≠ τ x := by
    intro x hx y hy hn
    have hu := on_boundary hx hy hn
    rw [show τ x = σ x from ite_eq_left hu]
    exact (PartialZ50.mem.mp (hl x hu)).2 y hy (mem_compl.mpr hn)
  let a : G.State C := ⟨SetBB50.patch U s τ,SetBB50.proper (mixed ht hσ hl) ho⟩
  refine ⟨B,a,hc',?_,G.pin_eq.mpr (fun x hx => (ite_eq_right hx).symm)⟩
  intro x hx
  rw [show a.val x = τ x from ite_eq_left hx]
  by_cases he : x ∈ boundary G U
  · rw [show τ x = σ x from ite_eq_left he]
    exact (mem_sdiff.mp (PartialZ50.mem.mp (hl x he)).1).1
  rw [show τ x = t.val x from ite_eq_right he]
  exact hB (ht x)

end TargetBB50
#print axioms TargetBB50.target
