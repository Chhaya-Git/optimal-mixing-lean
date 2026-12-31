module
public import Gibbs107

@[expose] public section

/-! Geometric interpolation of the empirical and reference laws. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {A : Type*} [Fintype A] {d : ℕ}

def hell (v w : A → ℝ) := ∑ a, (√(v a)-√(w a))^2
def affinity (v w : A → ℝ) := ∑ a, √(v a)*√(w a)
def tilt (v w : A → ℝ) (a : A) := √(v a)*√(w a) / affinity v w

variable {v w : A → ℝ} (hv : Law v) (hw : Law w)
  (hs : ∀ a, 0 < v a → 0 < w a)

include hv hw in
theorem affinity_eq : affinity v w = 1 - hell v w / 2 := by
  have he (a : A) : (√(v a)-√(w a))^2 = v a + w a - 2 * (√(v a)*√(w a)) := by
    rw [sub_sq, Real.sq_sqrt (hv.nn a), Real.sq_sqrt (hw.nn a)]
    ring
  unfold hell affinity
  simp only [he,sum_sub_distrib,sum_add_distrib,←mul_sum,hv.total,hw.total]
  ring

include hv hs
theorem affinity_pos : 0 < affinity v w := by
  obtain ⟨a,h⟩ := hv.some_pos
  exact lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr h) (Real.sqrt_pos.mpr (hs a h)))
    (single_le_sum (f:=fun i => √(v i)*√(w i)) (fun i _ => by positivity) (mem_univ a))

theorem tilt_law : Law (tilt v w) := by
  have h := affinity_pos hv hs
  refine ⟨fun a => div_nonneg (by positivity) h.le,?_⟩
  unfold tilt
  rw [← sum_div]
  exact div_self h.ne'

theorem tilt_pos (a : A) (ha : 0 < v a) : 0 < tilt v w a :=
  div_pos (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr (hs a ha))) (affinity_pos hv hs)

include hw in
theorem tilt_log :
    -entropy v / 2 + (∑ a, v a * log (w a))/2 + hell v w / 2 ≤
      ∑ a, v a * log (tilt v w a) := by
  have hz := affinity_pos hv hs
  have h (a : A) : v a * log (tilt v w a) =
      (v a * log (v a))/2 + (v a * log (w a))/2 - log (affinity v w)*v a := by
    rcases (hv.nn a).eq_or_lt with ha|ha
    · rw [← ha];ring
    have hb := hs a ha
    rw [tilt,log_div (by positivity) hz.ne',log_mul (by positivity) (by positivity),
      log_sqrt ha.le,log_sqrt hb.le]
    ring
  have h₁ := log_le_sub_one_of_pos hz
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,←sum_div,←sum_div,←mul_sum,hv.total]
  unfold entropy
  linarith only [h₁,affinity_eq hv hw]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.affinity_eq
#print axioms PaperB.Overlap107.tilt_law
#print axioms PaperB.Overlap107.tilt_log
