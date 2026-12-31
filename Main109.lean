module
public import Lower109
public import Coupon109
public import Collect109

@[expose] public section

/-! The entire missing-column estimate for exact-balance profiles in
the band. The simultaneous covering estimate for general overlaps is
still a separate hypothesis of the final rate theorem. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

theorem column_estimate109 (H : Scale d q ℓ r) (he : ℓ = log (d:ℝ))
    (hs : 0 ≤ Draw84.rate d q) : Columns d q r := by
  apply columns109 H
  intro x P D ha hx hh
  constructor
  · intro a hsrc ha'
    refine ⟨D.regular109 H a ha' hsrc,?_⟩
    have ht : Law (tilted x P a) :=
      tilt_law (freq_law (D.law a ha') D.len) (D.positive_ref ha')
    obtain ⟨hrow,hcol,hcell⟩ := D.normal109 H a ha' hsrc
    exact one_column109 H he D.p_pos hs ht ha hrow hcol hcell
  · apply D.collect109 H hx hh
    intro a hsrc ha'
    unfold omitCost
    rw [←add_assoc]
    exact D.coupon109 H ha a ha' hsrc

theorem Profile.unique109 (D : Profile x P) (hl : 10^36 ≤ ℓ)
    (he : ℓ = log (d:ℝ)) (hr : r = (d:ℝ)/q) (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10)
    (hs : exp (-(ℓ^2)/10) ≤ Draw84.rate d q) (hk : Covers d q)
    (hc : 2*Draw84.rate d q ≤ phi x P) :
    phi x P = 2*Draw84.rate d q ∧ Independent x P := by
  have H := scale_of_band D.bal.large hl he hr hb
  exact D.unique108 hl he hr hb hs hk (column_estimate109 H he ((exp_pos _).le.trans hs)) hc

theorem Profile.rate109 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) (hk : Covers d q) :
    phi x P ≤ 2*Draw84.rate d q ∧ (phi x P = 2*Draw84.rate d q → Independent x P) := by
  rcases lt_or_ge (phi x P) (2*Draw84.rate d q) with h|h
  · exact ⟨h.le,fun he => (h.ne he).elim⟩
  obtain ⟨he,hi⟩ := D.unique109 hl rfl rfl hb hs hk h
  exact ⟨he.le,fun _ => hi⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.column_estimate109
#print axioms PaperB.Overlap107.Profile.unique109
#print axioms PaperB.Overlap107.Profile.rate109

