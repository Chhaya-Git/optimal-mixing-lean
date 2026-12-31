module
public import Compatible118

@[expose] public section

/-! Exact pairing probability. The denominator counts all orderings of labelled ports and the numerator counts those respecting the reverse labels. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  {R : A → A} {L : B × Bool ↪ A}

theorem orders118 (e : J × Bool ≃ I) (hL : ∀ b u, R (L (b,u)) = L (b,!u))
    (f : I → A) (hs : ∀ i, f i ∈ Set.range L)
    (hr : ∀ b, hist115 f (L (b,true)) = hist115 f (L (b,false))) :
    (univ.filter fun σ : Equiv.Perm I => opp115 e R (f ∘ σ)).card =
      2^Fintype.card J * (Fintype.card J).factorial *
        ∏ b, (hist115 f (L (b,false))).factorial := by
  rw [perm_count115,compatible118 e hL f hs hr,stabilizer118,factor118 L f hs hr,
    ←prescribed118 (fun b => hist115 f (L (b,false))) (half118 e L f hs hr)]
  ring

theorem exact118 (e : J × Bool ≃ I) (hL : ∀ b u, R (L (b,u)) = L (b,!u))
    (f : I → A) (hs : ∀ i, f i ∈ Set.range L)
    (hr : ∀ b, hist115 f (L (b,true)) = hist115 f (L (b,false))) :
    shuffle115 f (opp115 e R) =
      (2:ℝ)^Fintype.card J * (Fintype.card J).factorial *
        (∏ b, ((hist115 f (L (b,false))).factorial:ℝ)) /
          (Fintype.card I).factorial := by
  rw [shuffle115,orders118 e hL f hs hr,Fintype.card_perm]
  push_cast
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.orders118
#print axioms PaperB.Overlap107.exact118
