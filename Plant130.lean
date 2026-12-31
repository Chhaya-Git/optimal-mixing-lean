module
public import Main129

@[expose] public section

/-! Exact planted expectation as a sum over balanced vertex decorations
and all pairings compatible with each decoration. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000

theorem plant130 {d q n : ℕ} (h : Even (n*d)) (ε : ℝ) (F : space125 d n → ℝ) :
    (∑ σ, plantedLaw126 d q ε n σ * F σ) =
      (∑ f ∈ singleSet115 (Fin n) d q (balancedOne118 d q ε), ∑ σ : space125 d n,
        if opp115 (deal125 h) Prod.swap (ports115 f ∘ σ) then F σ else 0) /
        (Fintype.card (space125 d n) * moment118 (deal125 h) q ε 1 : ℝ) := by
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hc : balancedCount118 (deal125 h) σ q ε =
      (((singleSet115 (Fin n) d q (balancedOne118 d q ε)).filter fun f =>
          opp115 (deal125 h) Prod.swap (ports115 f ∘ σ)).card : ℝ) := by
    rw [←realise_card115 (deal125 h) σ (singleSet115 (Fin n) d q (balancedOne118 d q ε))]
    refine congrArg (fun t : Finset (Fin n → Fin q) => (t.card:ℝ)) ?_
    ext c
    simp only [mem_filter]
  simp only [plantedLaw126,shifted126,shift125,pairLaw125,uniformWeight125,normalized125,
    dite_eq_left h,hc,div_eq_mul_inv,mul_inv_rev]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.plant130
