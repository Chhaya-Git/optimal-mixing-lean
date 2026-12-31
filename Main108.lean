module
public import Tight108
public import WordEquality108
public import Uniform108

@[expose] public section

/-! The only possible maximiser at exact balance, conditional on two
covering estimates. Both estimates appear as explicit hypotheses. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


def Independent (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  (∀ i j, x i j = 1/(q:ℝ)^2) ∧
    (∀ a b, freq (P a) b = if compat a b then 1/((q:ℝ)-1)^2 else 0) ∧
    (∀ a z, P a z = if valid a z then
      1 / ((univ.filter (fun z : Fin d → Cell q => valid a z)).card:ℝ) else 0)

variable {ℓ r : ℝ}

theorem Profile.flat_unique (D : Profile x P) (H : Scale d q ℓ r)
    (hs : 0 ≤ Draw84.rate d q) (hz : dev x = 0) (hk : CoverInput x P)
    (hc : 2*Draw84.rate d q ≤ phi x P) :
    phi x P = 2*Draw84.rate d q ∧ Independent x P := by
  obtain ⟨ht,hi,hu⟩ := D.flat_bound H hs hz hk
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr D.len
  have hh : hbar x P = 0 := by
    by_contra h
    have hp := mul_pos hd (D.hbar_nonneg.lt_of_ne (Ne.symm h))
    linarith only [ht,hc,hp]
  rw [hh,mul_zero] at hu ht
  refine ⟨by linarith only [ht,hc], dev_zero108 D.bal hz, D.zero_freq108 hz hh,?_⟩
  intro a
  have ha : 0 < cell x a := by
    have hq := H.qp
    rw [cell,dev_zero108 D.bal hz]
    positivity
  have hv := freq_law (D.law a ha) D.len
  have hp := D.positive_ref ha
  exact D.word_uniform hz hh a
    (word_equality D.len (D.law a ha) (D.support a ha) (tilt_law hv hp) (tilt_pos hv hp)
      (D.tight_word hz hc hi hu a))

theorem Profile.unique108 (D : Profile x P) (hl : 10^36 ≤ ℓ)
    (he : ℓ = log (d:ℝ)) (hr : r = (d:ℝ)/q) (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10)
    (hs : exp (-(ℓ^2)/10) ≤ Draw84.rate d q)
    (hk : Covers d q) (hcol : Columns d q r)
    (hc : 2*Draw84.rate d q ≤ phi x P) :
    phi x P = 2*Draw84.rate d q ∧ Independent x P := by
  have H := scale_of_band D.bal.large hl he hr hb
  have hz := D.must_be_flat H he hb hs hc hk hcol
  exact D.flat_unique H ((exp_pos _).le.trans hs) hz (hk D (flat_aligned D.bal hz)) hc

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.flat_unique
#print axioms PaperB.Overlap107.Profile.unique108

