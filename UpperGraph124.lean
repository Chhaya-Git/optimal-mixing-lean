module
public import Graph124

@[expose] public section

/-! Uniform first-moment upper bound by the unrestricted pairing moment. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset SlotsBF50
set_option maxHeartbeats 1500000

theorem upper_graph124 {V : Type} [Fintype V] {d m : ℕ} (hd : 0 < d)
    (hm : Fintype.card V*d = 2*m) (hn : 4*(d+1) ≤ Fintype.card V)
    (e : Deals V d m) (q : ℕ) (ε : ℝ) :
    exp (-4*(d:ℝ)^2) * ((∑ G ∈ EnsembleY50.ensemble V d, Z115 q ε G) /
      (EnsembleY50.ensemble V d).card) ≤ moment118 e q ε 1 := by
  let P := fun (G : Network V) (c : V → Fin q) =>
    frozen115 G c ∧ ∀ i, |emp115 c i - 1/(q:ℝ)| < ε
  let R := fun (σ : Equiv.Perm (V × Fin d)) (c : V → Fin q) =>
    decorate115 e σ c ∈ singleSet115 V d q (balancedOne118 d q ε)
  have ht := graph_transfer115 hd hm hn e P R (by
    intro σ c hs hc
    exact (member124 e σ c ε).mpr
      ⟨(valid_iff124 e σ c).mpr ((frozen_iff115 e σ hs c).mp hc.1),hc.2⟩)
  rw [←graphMean115,graphMean_eq115] at ht
  refine le_trans ?_ (ht.trans ?_)
  · apply le_of_eq
    congr 2
    exact sum_congr rfl fun G _ => by
      unfold Z115
      congr 2
      ext c
      simp only [mem_filter,P]
  apply le_of_eq
  unfold moment118
  congr 1
  exact sum_congr rfl fun σ _ => by
    rw [pow_one,balancedCount118]
    congr 2
    ext c
    simp only [mem_filter,R]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.upper_graph124
