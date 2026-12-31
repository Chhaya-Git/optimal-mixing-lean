module
public import Mean124

@[expose] public section

/-! A two-sided first moment and a constant lower probability on uniform simple regular graphs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50

theorem simple_count124 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ a p b B : ℝ, 0 < a ∧ 0 < p ∧ 0 < b ∧ 0 < B ∧
    ∀ᶠ n : ℕ in evenSizes115 d,
      let X := fun G : Network (Fin n) => exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G
      let M := (∑ G ∈ ensemble (Fin n) d, X G) / (ensemble (Fin n) d).card
      p ≤ EnsembleY50.uniform d (fun G => a ≤ X G) ∧ b ≤ M ∧ M ≤ B ∧
      ∀ t : ℝ, 0 < t → EnsembleY50.uniform d (fun G => t ≤ X G) ≤ B/t := by
  obtain ⟨a,p,ha,hp,hp'⟩ := chance_all124 hq hl hb hs
  obtain ⟨b,hb',h₁⟩ := chance_mean124 hq hl hb hs
  obtain ⟨B,hB,h₂⟩ := mean_bound124 hq hl hb hs
  refine ⟨a,p,b,B,ha,hp,hb',hB,?_⟩
  filter_upwards [hp',h₁,h₂] with n hn hlow hu
  dsimp only
  rw [←mul_sum,mul_div_assoc]
  refine ⟨hn,hlow,hu,?_⟩
  intro t ht
  rw [le_div_iff₀ ht,mul_comm]
  refine le_trans ?_ hu
  rw [EnsembleY50.uniform,←sum_boole,←mul_div_assoc,←mul_div_assoc,mul_sum,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (by positivity)
  split
  · next h => rw [mul_one]; exact h
  rw [mul_zero]
  exact mul_nonneg (exp_pos _).le (Nat.cast_nonneg _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.simple_count124
