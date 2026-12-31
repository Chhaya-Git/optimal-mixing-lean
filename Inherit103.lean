module
public import Simple103
public import Inherit45

@[expose] public section

/-! The radius-two excess can only decrease under deleting edges.
Only the second experiment uses the full radius-two bound. -/
noncomputable section
open scoped Classical
open Finset PaperB Shape45
namespace BandSimple103
variable {V : Type*} {G H : Network V}

theorem bounded_sub {k : ℕ} (h : ∀ y, H.nb y ⊆ G.nb y) (hg : GeometryG50.bounded G k) :
    GeometryG50.bounded H k := by
  intro g
  have h₁ := Inherit45.lost G H g
  have h₂ := card_sdiff_add_card_eq_card (Inherit45.ball_mono h g)
  have h₃ := card_sdiff_add_card_eq_card (Inherit45.edges_mono h g)
  have h₄ := hg g
  omega

theorem cost_I (G : Network V) (g p x : V) (hg : GeometryG50.bounded G 5) :
    (G.nb g \ I G g p x).card ≤ 12 := by
  have h1 := extra_card G g
  have h2 := Shape45.cost G g p x
  have h3 := hg g
  omega

end BandSimple103
#print axioms BandSimple103.bounded_sub
#print axioms BandSimple103.cost_I
