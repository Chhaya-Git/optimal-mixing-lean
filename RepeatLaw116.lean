module
public import Repeat116

@[expose] public section

/-! The count ratios are probabilities for oneWord114. In particular
the denominator in the conditional law is strictly positive, even at
the endpoint d = q - 1, when the repeat probability is zero. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Draw84
set_option maxHeartbeats 1500000
variable {q d : ℕ} {j i k : Fin q} {u v : Fin d}

theorem one_word_mass116 (j : Fin q) (E : (Fin d → Fin q) → Prop) [DecidablePred E] :
    (∑ z, if E z then oneWord114 d j z else 0) =
      ((univ.filter fun z : Fin d → Fin q => validOne114 j z ∧ E z).card:ℝ) /
        ((univ.filter fun z : Fin d → Fin q => validOne114 j z).card:ℝ) := by
  rw [←sum_boole,sum_div]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : E z <;> by_cases hv : validOne114 j z <;> simp [oneWord114,h,hv]

theorem first_letter116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j) (u : Fin d) :
    (∑ z, if z u = i then oneWord114 d j z else 0) = 1/((q:ℝ)-1) := by
  rw [one_word_mass116]
  exact first_chance116 hq hd hi u

theorem first_letter_pos116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j) (u : Fin d) :
    0 < ∑ z, if z u = i then oneWord114 d j z else 0 := by
  rw [first_letter116 hq hd hi]
  exact one_div_pos.mpr (by linarith only [size (balanced_flat114 hq)])

theorem conditional_ratio116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (j i k : Fin q) (u v : Fin d) :
    (∑ z, if z u = i ∧ z v = k then oneWord114 d j z else 0) /
      (∑ z, if z u = i then oneWord114 d j z else 0) = secondChance116 j i k u v := by
  have hQ : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have hm : 0 < ((univ.filter fun z : Fin d → Fin q => validOne114 j z).card:ℝ) := by
    rw [card_one114 hq]
    exact mul_pos (pow_pos hQ d) (p_pos (by omega) hd)
  rw [one_word_mass116,one_word_mass116,div_div_div_cancel_right₀ hm.ne']
  rfl

theorem second_letter116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j)
    (hk : k ≠ j) (hne : u ≠ v) :
    (∑ z, if z u = i ∧ z v = k then oneWord114 d j z else 0) /
      (∑ z, if z u = i then oneWord114 d j z else 0) =
      (1-theta116 d (q-1))/((q:ℝ)-1) + if i = k then theta116 d (q-1) else 0 := by
  rw [conditional_ratio116 hq hd,second_chance116 hq hd hi hk hne]

theorem two_letters116 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hi : i ≠ j)
    (k : Fin q) (hne : u ≠ v) :
    (∑ z, if z u = i ∧ z v = k then oneWord114 d j z else 0) =
      trans116 q (theta116 d (q-1)) (i,j) (j,k) / ((q:ℝ)-1) := by
  have he := (div_eq_iff (first_letter_pos116 hq hd hi u).ne').mp
    ((conditional_ratio116 hq hd j i k u v).trans (second_transition116 hq hd hi k hne))
  rw [he,first_letter116 hq hd hi,mul_one_div]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_word_mass116
#print axioms PaperB.Overlap107.first_letter116
#print axioms PaperB.Overlap107.first_letter_pos116
#print axioms PaperB.Overlap107.conditional_ratio116
#print axioms PaperB.Overlap107.second_letter116
#print axioms PaperB.Overlap107.two_letters116
