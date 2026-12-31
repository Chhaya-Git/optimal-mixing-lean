module
public import Weights131

@[expose] public section

/-! Crude polynomial domination of the contribution of an arbitrary
decoration. No lower bound on any of its edge frequencies is required. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

variable {K : Type} [Fintype K] {d n q : ℕ}

def term131 (h : Even (n*d)) (ε : ℝ) (ρ : Equiv.Perm K) (f : Fin n → marked118 (Fin q) d) :=
  volume130 (deal125 h) ρ f /
    ((Fintype.card (space125 d n):ℝ) * moment118 (deal125 h) q ε 1)

theorem total131 (h : Even (n*d)) (q : ℕ) (ε : ℝ) (ρ : Equiv.Perm K) :
    average131 ρ d q ε n =
      ∑ f ∈ singleSet115 (Fin n) d q (balancedOne118 d q ε), term131 h ε ρ f := by
  rw [average131,dite_eq_left h,sum_div]
  rfl

theorem volume_le131 (h : Even (n*d)) (ρ : Equiv.Perm K) (f : Fin n → marked118 (Fin q) d) :
    volume130 (deal125 h) ρ f ≤ (n:ℝ)^(Fintype.card K) * ((d:ℝ)*(d-1))^(Fintype.card K) *
      choices130 (deal125 h) Prod.swap (ports115 f) := by
  have hd : ((d*(d-1):ℕ):ℝ) = (d:ℝ)*(d-1) := by cases d <;> simp
  calc
    _ ≤ ∑ _x : {x : system128 K (Fin n) d // good128 x},
        choices130 (deal125 h) Prod.swap (ports115 f) := by
      refine sum_le_sum fun x _ => Nat.cast_le.mpr (card_le_card ?_)
      intro σ hσ
      simp only [conditioned130,mem_filter] at hσ ⊢
      exact ⟨hσ.1,hσ.2.1⟩
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_subtype,count_good128,
        Fintype.card_fin,←hd]
      refine mul_le_mul_of_nonneg_right ?_ (by unfold choices130; positivity)
      exact_mod_cast Nat.mul_le_mul_right ((d*(d-1))^Fintype.card K)
        (Nat.descFactorial_le_pow n (Fintype.card K))

theorem crude131 (h : Even (n*d)) (ε : ℝ) (ρ : Equiv.Perm K) (f : Fin n → marked118 (Fin q) d) :
    0 ≤ term131 h ε ρ f ∧ term131 h ε ρ f ≤ (n:ℝ)^(Fintype.card K) *
      ((d:ℝ)*(d-1))^(Fintype.card K) * weight131 h ε f := by
  constructor
  · unfold term131 volume130 moment118 balancedCount118
    positivity
  rw [term131,weight131,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (volume_le131 h ρ f)
    (by unfold moment118 balancedCount118; positivity)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.total131
#print axioms PaperB.Overlap107.volume_le131
#print axioms PaperB.Overlap107.crude131
