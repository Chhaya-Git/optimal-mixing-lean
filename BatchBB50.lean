module
public import SetBB50
public import Batch50Replay

@[expose] public section

/-! Execute the candidate batch by legal single-site updates, leaving the exterior unchanged. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace BatchBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
theorem path (P : Problem G S s.val B L d ℓ) (hs : S ⊆ U)
    (hl : ∀ x ∈ S, L x ⊆ legal G Sᶜ s.val B x)
    (hx : (X.card:ℝ) ≤ Fintype.card V/(d:ℝ)^5) :
    ∃ t, ReflTransGen (G.move U) s t ∧ (∀ x ∉ S, t.val x = s.val x) ∧
      (∀ x ∈ X ∩ S, t.val x ∈ L x) ∧ ∀ x ∈ S, t.val x = s.val x ∨ t.val x ∈ L x := by
  let _ : Nonempty C := Fintype.card_pos_iff.mp P.range.colors
  obtain ⟨Y,c,τ,H,hτ,h⟩ := SelectBA50.assignment P hx
  have hu : ∀ x ∈ Y, τ x ∈ L x := fun x hx => (H.good x hx).1 (h x hx)
  have ho : ∀ x ∈ Y, ∀ y ∈ G.nb x, y ∉ Y → s.val y ≠ τ x := by
    intro x hx y hy hn
    by_cases he : y ∈ S
    · intro hz
      exact hn (H.closed x hx y (edge.mpr ⟨hy,hz.symm ▸ h x hx⟩) he)
    exact (PartialZ50.mem.mp (hl x (H.sub hx) (hu x hx))).2 y hy (mem_compl.mpr he)
  have hf : ∀ T ⊆ Y, T.Nonempty → ∃ x ∈ T, ∀ y ∈ G.nb x, y ∈ T → s.val y ≠ τ x := by
    intro T ht hn
    obtain ⟨x,hx,he⟩ := H.first T ht hn
    exact ⟨x,hx,fun y hy hv hz => he y (edge.mpr ⟨hy,hz.symm ▸ h x (ht hx)⟩) hv⟩
  obtain ⟨t,hr,he,hf⟩ := SetBB50.path (H.sub.trans hs) hτ ho hf
  have hh : ∀ x ∈ Y, t.val x ∈ L x := fun x hx => by rw [he x hx]; exact hu x hx
  refine ⟨t,hr,fun x hx => hf x (fun h => hx (H.sub h)),fun x hx => hh x (H.seed hx),?_⟩
  intro x _
  by_cases hx : x ∈ Y
  · exact Or.inr (hh x hx)
  exact Or.inl (hf x hx)

end BatchBB50
#print axioms BatchBB50.path
