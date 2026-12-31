module
public import Mean108
public import DeltaFinal107

@[expose] public section

/-! Costs for the marginals of the tilted law and for its deviation
from independence. All source averages are taken with weights x. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


theorem Profile.mean_tilt (D : Profile x P) (hq : (4:ℝ) ≤ q) :
    (∑ a, cell x a * Mzero a (tilted x P a)) ≤ 16 * dev x / q + 6*q*hbar x P := by
  have step (a : Cell q) : cell x a * Mzero a (tilted x P a) ≤
      2*(cell x a*Mzero a (ref x a)) + 6*q*(cell x a*hsrc x P a) := by
    rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
    · simp [←ha]
    have h := mul_le_mul_of_nonneg_left (mzero_tilt a (freq_law (D.law a ha) D.len)
      (ref_law D.bal a) (D.positive_ref ha)) ha.le
    unfold tilted hsrc
    linarith only [h]
  refine (sum_le_sum (s:=univ) fun a _ => step a).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add ((mul_le_mul_of_nonneg_left (mean_ref D.bal hq)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)) le_rfl

def costs (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ)
    (u v : ℝ) (a : Cell q) :=
  u*Mzero a (tilted x P a) + v*deltaSq (tilted x P a)

def resS (q : ℕ) (u v : ℝ) := 16*u/q + 2000*v/(q:ℝ)^2
def resH (q : ℕ) (u v : ℝ) := 6*u*q + 13000*v/√q

theorem Profile.residual_bound (D : Profile x P) (hq : (200:ℝ) ≤ q)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    residual x P (1/√q) (costs x P u v) ≤ resS q u v * dev x + resH q u v * hbar x P := by
  have step (a : Cell q) :
      cell x a * (if hsrc x P a < 1/√q then costs x P u v a else 0) ≤
        u*(cell x a * Mzero a (tilted x P a)) + (2000*v*(dev x/(q:ℝ)^2))*cell x a +
          (13000*v/√q)*(cell x a*hsrc x P a) := by
    rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
    · simp [←ha]
    split
    · next hh =>
        have h := delta_bound D.bal hq a (freq_law (D.law a ha) D.len) (D.positive_ref ha) hh.le
        unfold costs tilted hsrc
        refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left h hv)) ha.le).trans_eq ?_
        ring
    · have hm : 0 ≤ Mzero a (tilted x P a) := add_nonneg
        (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
      have hd := dev_nn x
      have hh : 0 ≤ hsrc x P a := hell_nonneg _ _
      rw [mul_zero]
      positivity
  refine (sum_le_sum (s:=univ) fun a _ => step a).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,(cell_law D.bal).total,mul_one]
  have ht := D.mean_tilt (by linarith only [hq])
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht hu) le_rfl) le_rfl).trans_eq ?_
  unfold resS resH hbar hsrc
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.mean_tilt
#print axioms PaperB.Overlap107.Profile.residual_bound

