module
public import OneProduct114

@[expose] public section

/-! The reference weight is constant on the support. Pairing two
independent copies squares the normalising constant. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {d q : ℕ}

def referenceSize117 (d q : ℕ) : ℝ :=
  (q:ℝ) * (((q:ℝ)-1)^d * Draw84.p d (q-1))

theorem reference_size117 (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    0 < referenceSize117 d q ∧
    log (referenceSize117 d q) - (d:ℝ)/2 * log ((q:ℝ)*((q:ℝ)-1)) = Draw84.rate d q := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hp := Draw84.p_pos (by omega) hd
  have hw := mul_pos (pow_pos hQ d) hp
  refine ⟨mul_pos hq' hw,?_⟩
  have hdiv : 1 - 1/(q:ℝ) = ((q:ℝ)-1)/q := by field_simp
  rw [referenceSize117,log_mul hq'.ne' hw.ne',log_mul (pow_pos hQ d).ne' hp.ne',
    log_pow,log_mul hq'.ne' hQ.ne',Draw84.rate,hdiv,log_div hQ.ne' hq'.ne']
  ring

theorem one_reference117 (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    ∃ W : ℝ, 0 < W ∧
      (∀ (a : Fin q) (z : Fin d → Fin q), validOne114 a z →
        1/(q:ℝ) * oneWord114 d a z = 1/W) ∧
      log W - (d:ℝ)/2 * log ((q:ℝ)*((q:ℝ)-1)) = Draw84.rate d q := by
  obtain ⟨hp,he⟩ := reference_size117 hq hd
  refine ⟨referenceSize117 d q,hp,?_,he⟩
  intro a z hz
  rw [oneWord114,ite_eq_left hz,card_one114 hq,div_mul_div_comm,one_mul]
  rfl

theorem two_reference117 (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    ∃ W : ℝ, 0 < W ∧
      (∀ (a : Cell q) (z : Fin d → Cell q), valid a z →
        1/(q:ℝ)^2 * productWord114 d a z = 1/W) ∧
      log W - (d:ℝ)/2 * log ((q:ℝ)^2*((q:ℝ)-1)^2) = 2 * Draw84.rate d q := by
  obtain ⟨hp,he⟩ := reference_size117 hq hd
  refine ⟨(referenceSize117 d q)^2,pow_pos hp _,?_,?_⟩
  · intro a z hz
    rw [productWord114,ite_eq_left hz,card_pair114 hq,div_mul_div_comm,one_mul,
      referenceSize117,mul_pow (q:ℝ)]
  rw [←mul_pow,log_pow,log_pow,←he]
  push_cast
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.reference_size117
#print axioms PaperB.Overlap107.one_reference117
#print axioms PaperB.Overlap107.two_reference117
