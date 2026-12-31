module
public import Manuscript110
public import Positive84

@[expose] public section

/-! In the transition band the probability inside the logarithm is
strictly positive. Identify it with the actual surjective word count. -/
noncomputable section
open scoped Classical
namespace PaperB.Results110
open Real Draw84
set_option maxHeartbeats 1800000

def coverFraction (d q : ℕ) : ℝ :=
  (Fintype.card {f : Fin d → Fin (q-1) // Function.Surjective f} : ℝ) /
    Fintype.card (Fin d → Fin (q-1))

theorem positive_in_band {d q : ℕ} (_hd : 0 < d) (hq : 2 ≤ q)
    (hl : 100 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log d - 2*log (log d) + log 2)| ≤ 1/10) :
    0 < coverFraction d q := by
  have hp : 0 < log (d:ℝ) := by linarith only [hl]
  have h := log_le_sub_one_of_pos (show 0 < log (d:ℝ)/4 by positivity)
  rw [log_div hp.ne' (by norm_num)] at h
  have h₁ : 1 ≤ (d:ℝ)/q := by
    linarith only [hl,h,(abs_le.mp hb).1,log_nonneg (by norm_num : (1:ℝ) ≤ 2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hk : q ≤ d := by exact_mod_cast (one_le_div hq').mp h₁
  unfold coverFraction
  rw [← p_eq_surjective_fraction d (q-1) (by omega)]
  exact p_pos (by omega) (by omega)

theorem Q_count {d q : ℕ} (hd : 0 < d) (hl : 100 ≤ log (d:ℝ)) :
    Q d q ↔
      let ℓ := log (d:ℝ)
      let L := ℓ - 2*log ℓ + log 2
      let r := (d:ℝ)/q
      let p₀ := coverFraction d q
      let s := log q + (d:ℝ)/2*log (1-1/(q:ℝ)) + log p₀
      2 ≤ q ∧ q ≤ 2*d ∧
        (r ≤ L-1/10 ∨ (|r-L| ≤ 1/10 ∧ 0 < p₀ ∧ s ≤ -1/(q:ℝ))) := by
  by_cases hq : 2 ≤ q
  · have he : p d (q-1) = coverFraction d q :=
      p_eq_surjective_fraction d (q-1) (by omega)
    unfold Q
    dsimp only
    rw [rate,he]
    have hp := positive_in_band hd hq hl
    tauto
  · simp [Q,hq]

end PaperB.Results110
#print axioms PaperB.Results110.positive_in_band
#print axioms PaperB.Results110.Q_count

