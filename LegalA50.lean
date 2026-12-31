module
public import ProfileA50

@[expose] public section

/-! For a graph ordering the missing colours in a row are precisely the legal colours at its vertex. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace LegalA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open OrdersA50 PoolA50 CountA50 TailO50 MeanO50

def event (σ : V → C) (k : ℕ) (p : ℝ) (G : Network V) :=
  ∃ h : G.proper σ,
    p*Fintype.card V < mass (fun v => (G.legal v (⟨σ,h⟩ : G.State C)).card ≤ k)

omit [Fintype V] in
lemma legal (o : Ordered X d) (h : o.1.1.proper σ) (v : V) :
    o.1.1.legal v (⟨σ,h⟩ : o.1.1.State C) = vacant (labels σ o v) := by
  ext i
  rw [Network.allowed,vacant,mem_filter]
  simp only [mem_univ,true_and,AvoidO50.noneAt,labels]
  constructor
  · exact fun h j _ => (h _ (adjacent o v j)).symm
  intro h y hy
  obtain ⟨j,rfl⟩ := (OrdersA50.range o _ _).mp hy
  exact (h j trivial).symm

theorem bad (h : ∀ G ∈ X, event σ k p G) (hr : r ∈ arrays X σ d) :
    RowsO50.bad k p r := by
  obtain ⟨⟨o,rfl⟩⟩ := occurs.mp hr
  obtain ⟨hp,he⟩ := h _ o.1.2
  simpa only [Rare44.mass,legal o hp,RowsO50.bad,RowsO50.count,short] using he

theorem witness {G : Network V} (hf : ¬BoundsE50.Poor G C p k) :
    ∃ σ : V → C, event σ k p G := by
  unfold BoundsE50.Poor at hf
  push Not at hf
  obtain ⟨⟨σ,hp⟩,hu⟩ := hf
  exact ⟨σ,hp,hu⟩

end LegalA50
#print axioms LegalA50.legal
#print axioms LegalA50.bad
#print axioms LegalA50.witness
