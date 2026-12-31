module
public import Gibbs107
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

/-! A convex combination of complex numbers on the unit circle has
modulus one only when the phases agree throughout its support. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1200000
variable {A : Type} [Fintype A] {μ : A → ℝ} {f : A → ℂ}

theorem peak_le118 (hm : Law μ) (hu : ∀ a, 0 < μ a → ‖f a‖ = 1) :
    ‖∑ a, (μ a:ℂ) * f a‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Eq.trans ?_ hm.total
  refine sum_congr rfl fun a _ => ?_
  rw [norm_mul,Complex.norm_of_nonneg (hm.nn a)]
  rcases (hm.nn a).eq_or_lt with ha|ha
  · rw [←ha,zero_mul]
  rw [hu a ha,mul_one]

theorem peak_var118 (hm : Law μ) (hu : ∀ a, 0 < μ a → ‖f a‖ = 1) :
    let z := ∑ a, (μ a:ℂ) * f a
    (∑ a, μ a * ‖f a - z‖^2) = 1 - ‖z‖^2 := by
  intro z
  have hf : ∑ a, μ a * Complex.normSq (f a) = 1 := by
    refine Eq.trans ?_ hm.total
    refine sum_congr rfl fun a _ => ?_
    rcases (hm.nn a).eq_or_lt with ha|ha
    · rw [←ha,zero_mul]
    rw [Complex.normSq_eq_norm_sq,hu a ha,one_pow,mul_one]
  have hz : ∑ a, μ a * (f a * conj z).re = Complex.normSq z := by
    calc
      _ = (∑ a, ((μ a:ℂ) * f a) * conj z).re := by
        rw [Complex.re_sum]
        refine sum_congr rfl fun a _ => ?_
        simp [mul_assoc,Complex.mul_re]
      _ = _ := by
        rw [←sum_mul]
        change (z * conj z).re = _
        rw [Complex.mul_conj,Complex.ofReal_re]
  simp only [Complex.sq_norm,Complex.normSq_sub,mul_sub,mul_add,sum_sub_distrib,
    sum_add_distrib,hf,←sum_mul,hm.total]
  simp_rw [mul_left_comm (μ _) 2]
  rw [←mul_sum,hz]
  ring

theorem peak118 (hm : Law μ) (hu : ∀ a, 0 < μ a → ‖f a‖ = 1)
    (he : ‖∑ a, (μ a:ℂ) * f a‖ = 1) :
    ∀ a b, 0 < μ a → 0 < μ b → f a = f b := by
  let z := ∑ a, (μ a:ℂ) * f a
  have hv : ∑ a, μ a * ‖f a - z‖^2 = 0 := by
    rw [peak_var118 hm hu,he,one_pow,sub_self]
  have same (a : A) (ha : 0 < μ a) : f a = z := by
    by_contra h
    have ht := mul_pos ha (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2)
    exact ht.not_ge ((single_le_sum (f:=fun i => μ i * ‖f i - z‖^2)
      (fun i _ => mul_nonneg (hm.nn i) (sq_nonneg _)) (mem_univ a)).trans hv.le)
  exact fun a b ha hb => (same a ha).trans (same b hb).symm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.peak_le118
#print axioms PaperB.Overlap107.peak_var118
#print axioms PaperB.Overlap107.peak118
