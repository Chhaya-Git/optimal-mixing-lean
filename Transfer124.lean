module
public import Main115
public import Chance124

@[expose] public section

/-! Every balanced frozen colouring is frozen. The lower probability
bound therefore transfers to the unrestricted count and gives the
corresponding first moment lower bound. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 1500000
variable {d q : ℕ}

theorem chance_all124 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ a p : ℝ, 0 < a ∧ 0 < p ∧ ∀ᶠ n : ℕ in evenSizes115 d,
      p ≤ EnsembleY50.uniform d
        (fun G : Network (Fin n) => a ≤ exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G) := by
  obtain ⟨δ,a,p,hδ,ha,hp,h⟩ := graph_chance124 hq hl hb hs
  refine ⟨a,p,ha,hp,?_⟩
  filter_upwards [h δ hδ le_rfl] with n hn
  refine hn.trans ?_
  unfold EnsembleY50.uniform
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine card_le_card fun G hG => ?_
  obtain ⟨hmem,hz⟩ := mem_filter.mp hG
  refine mem_filter.mpr ⟨hmem,hz.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)⟩
  exact sub_nonneg.mp ((yz115 q δ G).symm ▸ Nat.cast_nonneg _)

theorem chance_mean124 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in evenSizes115 d,
      a ≤ exp (-((n:ℝ)*Draw84.rate d q)) *
      ((∑ G ∈ ensemble (Fin n) d, Y115 q G) / (ensemble (Fin n) d).card) := by
  obtain ⟨a,p,ha,hp,h⟩ := chance_all124 hq hl hb hs
  refine ⟨a*p,mul_pos ha hp,?_⟩
  filter_upwards [h] with n hn
  refine (mul_le_mul_of_nonneg_left hn ha.le).trans ?_
  rw [EnsembleY50.uniform,←sum_boole,←mul_div_assoc,←mul_div_assoc,mul_sum,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (by positivity)
  split
  · next he => rw [mul_one]; exact he
  rw [mul_zero]
  exact mul_nonneg (exp_pos _).le (Nat.cast_nonneg _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.chance_all124
#print axioms PaperB.Overlap107.chance_mean124
