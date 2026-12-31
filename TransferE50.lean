module
public import BoundsE50

@[expose] public section

/-! Restoring pin colours transfers the same three ambient
tests to both families of cut graphs. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Root44 Marked44
namespace TransferE50
set_option maxHeartbeats 550000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {x v y : V} {a i : C} {m k k₀ N : ℕ} {ℓ b p : ℝ}

open PlanE50 RealizeE50 BoundsE50

def realizes (G : Network V) (L : V → Finset C) (P : Finset V)
    (x : V) (S : Finset V) (a : C) :=
  ∀ s : LState (Free45.cut G P) L, ∃ σ : G.State C,
    Matches (⟨σ,P,x,S,a⟩ : Plan G C) s

variable {M : ℕ} {K : ℝ} {P S : Finset V}

theorem transfer (D : Bounds G C p ℓ b M k₀ k N)
    (H : Frame45.Frame (Free45.cut G P) L ℓ K)
    (hP : P.card ≤ M) (hS : S ⊆ G.nb x)
    (h : realizes G L P x S a) :
    GridD50.grid (Free45.cut G P) L ℓ b k N x ∧
    InitialD50.fixed (Free45.cut G P) L ℓ p k₀ k x := by
  refine ⟨?_,D.margin,D.order,D.lower,?_,?_⟩
  · intro s hs j hj
    obtain ⟨σ,he⟩ := h s
    let d : Plan G C := ⟨σ,P,x,S,a⟩
    have hp := D.order.trans D.palette
    have hm : mass (d.brief k) ≤ (Fintype.card V:ℝ)/200 := (count he hp).symm.le.trans hs
    exact (test he hp H (2/ScalesD50.price (b/ℓ) j)).trans (D.grid d hP hS hm j hj)
  · intro s
    obtain ⟨σ,he⟩ := h s
    have ht := BoundsE50.short (G:=G) (L:=L) (m:=k₀) (p:=p)
      (d:=⟨σ,P,x,S,a⟩) (s:=s) he D.palette D.poor
    exact ht
  intro s hs
  obtain ⟨σ,he⟩ := h s
  let d : Plan G C := ⟨σ,P,x,S,a⟩
  have hm : mass (d.brief k₀) ≤ p*Fintype.card V := (count he D.palette).symm.le.trans hs
  exact (test he D.palette H (2*k)).trans (D.fixed d hP hS hm)

end TransferE50
#print axioms TransferE50.transfer
