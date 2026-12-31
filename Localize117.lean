module
public import Quadratic117
public import Window117

@[expose] public section

/-! Localize both variational problems to a window of logarithmic width in the central limit scaling. The tolerance on the individual proportions in the second moment is fixed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d q : ℕ}

theorem window_gap117 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      (∀ Z ∈ oneFeasible114 d q, Z ∉ oneBall117 d q (window117 n) →
        onePhi114 Z.1 Z.2 ≤ Draw84.rate d q - mOne117 q/10*(window117 n)^2) ∧
      (∀ Z ∈ feasible114 d q, Z ∉ twoBall117 d q (window117 n) → near114 Z.1 ε →
        phi Z.1 Z.2 ≤ 2*Draw84.rate d q - mTwo117 q/10*(window117 n)^2) := by
  have H := scale_of_band hq hl rfl rfl hb
  obtain ⟨_,hd,hp,ho,ht⟩ := H.params117
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hp
  obtain ⟨hu,hc⟩ := one_ball117 hq hd (radius_pos117 hd' ho)
  obtain ⟨hv,hp'⟩ := two_ball117 hq hd (radius_pos117 hd' ht)
  obtain ⟨ε,δ,hε,hδ,h₁,h₂⟩ := both_gaps114 hq hl hb hs hu hc hv hp'
  have small (M : ℝ) : ∀ᶠ n in atTop, M/10*(window117 n)^2 ≤ δ := by
    have hh := (window_tendsto117.pow 2).const_mul (M/10)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
    exact hh.eventually (ge_mem_nhds hδ)
  refine ⟨ε,hε,?_⟩
  filter_upwards [small (mOne117 q),small (mTwo117 q)] with n hn hm
  constructor
  · intro Z hz ho'
    by_cases h : Z ∈ oneBall117 d q (radius117 d (mOne117 q))
    · exact (H.quadratic_one117 hz h).trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (energy_far117 (window_nn117 n) ho') (by positivity)) _)
    exact (h₁ Z hz h).trans (sub_le_sub_left hn _)
  intro Z hz ht' hε'
  by_cases h : Z ∈ twoBall117 d q (radius117 d (mTwo117 q))
  · exact (H.quadratic_two117 hz h).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (energy_far117 (window_nn117 n) ht') (by positivity)) _)
  exact (h₂ Z hz h hε').trans (sub_le_sub_left hm _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.window_gap117
