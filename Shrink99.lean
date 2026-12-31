module
public import Main98
public import ProbabilityZ50

@[expose] public section

namespace PaperB.Clear97
open Penalty87

/-- Strict inequality against the rounded deletion count still leaves
at least one quarter of the original palette, without a rounding loss. -/
theorem deletion99 {q j : ℕ} (hj : j < deletionLimit q) :
    j < q ∧ q ≤ 4*(q-j) := by
  unfold deletionLimit at hj
  omega

/-- The additional reduction in the active fraction absorbs the larger
comparison palette used only in the random graph estimate. -/
theorem shrink99 {n a d q j Q : ℕ} {ℓ C₀ : ℝ}
    (hn : 0 < (n:ℝ)) (hl : 10^36 ≤ ℓ) (hc : 100 ≤ C₀)
    (hq : ℓ ≤ (q:ℝ)) (hload : (d:ℝ)/q ≤ ℓ) (hQ : (Q:ℝ) ≤ (1+2/ℓ)*q)
    (hj : j < deletionLimit q) (ht : (a:ℝ)/n ≤ 1-C₀/ℓ)
    (hi : (a:ℝ)/n ≤ 1-(j:ℝ)/deletionLimit q) :
    WindowZ50.shrink n Q a (q-j) ∧ (d:ℝ)/(4*ℓ) ≤ ((q-j:ℕ):ℝ) := by
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hq₀ := hl₀.trans_le hq
  obtain ⟨hj',hp⟩ := deletion99 hj
  constructor
  · let t := (a:ℝ)/n
    have ht₀ : 0 ≤ t := by unfold t; positivity
    have hgap : 100/ℓ ≤ 1-t := by
      refine (div_le_div_of_nonneg_right hc hl₀.le).trans ?_
      unfold t
      linarith only [ht]
    have ht₁ : t ≤ 1 := by linarith only [hgap,show 0 < 100/ℓ by positivity]
    have hlim : (deletionLimit q:ℝ) ≤ 19/25*(q:ℝ) := by
      have hq' : 100 ≤ q := by
        exact_mod_cast (show 100 ≤ (q:ℝ) by linarith only [hl,hq])
      have h : 25*(deletionLimit q:ℝ) ≤ 19*q := by
        exact_mod_cast (show 25*deletionLimit q ≤ 19*q by unfold deletionLimit; omega)
      linarith only [h]
    have hj₀ : (0:ℝ) < deletionLimit q := Nat.cast_pos.mpr (by omega)
    have hju : (j:ℝ) ≤ (1-t)*(19/25*q) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hlim (sub_nonneg.mpr ht₁))
      rw [← div_le_iff₀ hj₀]
      unfold t
      linarith only [hi]
    have haux : (1+4*t)*(1+2/ℓ) ≤ 1+4*t+(1-t)/5 := by
      rw [div_le_iff₀ hl₀] at hgap
      field_simp
      linarith only [hgap, ht₁]
    have hratio : (1+4*t)*Q ≤ 5*((q-j:ℕ):ℝ) := by
      rw [Nat.cast_sub hj'.le]
      linarith only [mul_le_mul_of_nonneg_left hQ (show 0 ≤ 1+4*t by positivity),
        mul_le_mul_of_nonneg_right haux hq₀.le,hju]
    unfold WindowZ50.shrink
    rw [← div_le_iff₀ hn]
    refine le_trans ?_ hratio
    unfold t
    exact le_of_eq (by field_simp)
  · have hq' : (q:ℝ) ≤ 4*((q-j:ℕ):ℝ) := by exact_mod_cast hp
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hq₀).mp hload,mul_le_mul_of_nonneg_left hq' hl₀.le]

end PaperB.Clear97
#print axioms PaperB.Clear97.deletion99
#print axioms PaperB.Clear97.shrink99
