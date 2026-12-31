module
public import Main129

@[expose] public section

/-! The normalized balanced count has uniformly bounded second moment
without assuming convergence to the sharp cycle constant. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1500000

theorem ratio_bound130 {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ᶠ n in evenSizes115 d,
      sq125 (pairLaw125 d n) (normalized125 d q ε n) ≤ C := by
  obtain ⟨δ₁,a,hδ₁,ha,h₁⟩ := first_floor125 hq hl hb hs
  obtain ⟨δ₂,K,hδ₂,hK,h₂⟩ := moment_upper121 hq hl hb hs
  refine ⟨min δ₁ δ₂,K/a^2,lt_min hδ₁ hδ₂,?_⟩
  intro ε he hε
  obtain ⟨n₁,hlow⟩ := h₁ ε he (le_min_iff.mp hε).1
  obtain ⟨n₂,hhigh⟩ := h₂ ε he (le_min_iff.mp hε).2
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (max 1 (max n₁ n₂))).filter_mono (evenSizes115.le d)] with n hn hn'
  obtain ⟨hpos,hbnd⟩ := max_le_iff.mp hn'
  have : Nonempty (Fin n) := ⟨⟨0,hpos⟩⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hbnd
  have hlo := hlow (Fin n) _ (deal125 hn) (by simpa using hn₁)
  have hup := (hhigh (Fin n) _ (deal125 hn) (by simpa using hn₂)).2
  let z := exp (-((Fintype.card (Fin n):ℝ)*Draw84.rate d q))
  have hz : 0 < z := exp_pos _
  have hz' : z^2 = exp (-(Fintype.card (Fin n):ℝ)*(2*Draw84.rate d q)) := by
    unfold z
    rw [sq,←exp_add]
    congr 1
    ring
  rw [exact_ratio126,ratio126,dite_eq_left hn,
    ←mul_div_mul_left _ _ (pow_pos hz 2).ne',←mul_pow]
  rw [←hz'] at hup
  refine (div_le_div_of_nonneg_right hup (sq_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left hK.le (pow_pos ha 2) (pow_le_pow_left₀ ha.le hlo 2)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ratio_bound130
