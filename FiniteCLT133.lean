module
public import Centred133
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-! The finite-alphabet central limit estimate for a centered phase. The
phase may vary with the sample size, provided it converges at each atom. -/
noncomputable section
namespace PaperB.Overlap107
open Finset Filter
set_option maxHeartbeats 1800000

theorem phase_taylor133 {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (nhds a)) :
    Tendsto (fun n : ℕ => (n:ℂ) *
      (Complex.exp (↑(x n / Real.sqrt (n:ℝ)) * Complex.I) - 1 -
        ↑(x n / Real.sqrt (n:ℝ)) * Complex.I)) atTop (nhds (-(a:ℂ)^2 / 2)) := by
  let z := fun n : ℕ => (↑(x n / Real.sqrt (n:ℝ)) : ℂ) * Complex.I
  have hz : Tendsto z atTop (nhds 0) := by
    have h := hx.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [z,Function.comp_def,Complex.ofReal_zero,zero_mul] using
      ((Complex.continuous_ofReal.tendsto _).comp h).mul_const Complex.I
  have hs : Tendsto (fun n : ℕ => (n:ℂ) * (z n)^2) atTop (nhds (-(a:ℂ)^2)) := by
    refine (((Complex.continuous_ofReal.tendsto _).comp hx).pow 2).neg.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    change -(x n:ℂ)^2 = (n:ℂ) * (z n)^2
    rw [show z n = (↑(x n / Real.sqrt (n:ℝ)) : ℂ)*Complex.I from rfl,
      mul_pow,Complex.I_sq,←Complex.ofReal_pow (x n / Real.sqrt (n:ℝ)),div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have he := ((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hz).tendsto_div_nhds_zero
  let E := fun y : ℂ => Complex.exp y - (1 + y + y^2 / 2)
  have hE : Tendsto (fun n => E (z n)/(z n)^2) atTop (nhds 0) := by
    simpa [E,Function.comp_def,sum_range_succ,Nat.factorial] using he
  have hlim := (hs.mul hE).add (hs.div_const 2)
  rw [mul_zero,zero_add] at hlim
  refine hlim.congr fun n => ?_
  change (n:ℂ) * (z n)^2 * (E (z n)/(z n)^2) + (n:ℂ)*(z n)^2/2 =
    (n:ℂ)*(Complex.exp (z n)-1-z n)
  by_cases h : z n = 0
  · simp [h,E]
  rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 h)]
  unfold E
  ring

variable {A : Type} [Fintype A] {μ : A → ℝ}

theorem char_step133 (hm : Law μ) {g : ℕ → A → ℝ} {f : A → ℝ}
    (hg : ∀ a, Tendsto (fun n => g n a) atTop (nhds (f a)))
    (hc : ∀ n, (∑ a, μ a * g n a) = 0) :
    Tendsto (fun n : ℕ => (n:ℂ) * ((∑ a, (μ a:ℂ) *
      Complex.exp (↑(g n a / Real.sqrt (n:ℝ)) * Complex.I)) - 1)) atTop
      (nhds (↑(-(∑ a, μ a * (f a)^2)/2) : ℂ)) := by
  have hs := tendsto_finsetSum univ fun a _ => (phase_taylor133 (hg a)).const_mul (μ a:ℂ)
  have he : (∑ a, (μ a:ℂ)*(-(f a:ℂ)^2/2)) = (↑(-(∑ a, μ a * (f a)^2)/2) : ℂ) := by
    push_cast
    simp only [←mul_div_assoc,mul_neg,←sum_div,sum_neg_distrib]
  rw [he] at hs
  have hμ : (∑ a, (μ a:ℂ)) = 1 := by exact_mod_cast hm.total
  refine hs.congr fun n => ?_
  have hu : (∑ a, (μ a:ℂ) * (↑(g n a / Real.sqrt (n:ℝ)) * Complex.I)) = 0 := by
    have h : (∑ a, (μ a:ℂ)*(g n a:ℂ)) = 0 := by exact_mod_cast hc n
    simp only [Complex.ofReal_div,←mul_assoc,←mul_div_assoc,←sum_mul,←sum_div,h,
      zero_div,zero_mul]
  simp only [mul_left_comm (μ _:ℂ) (n:ℂ),←mul_sum,mul_sub,mul_one,sum_sub_distrib,
    ←sum_mul,hμ,hu,mul_zero,sub_zero,one_mul]


theorem moving_clt133 (hm : Law μ) {g : ℕ → A → ℝ} {f : A → ℝ}
    (hg : ∀ a, Tendsto (fun n => g n a) atTop (nhds (f a)))
    (hc : ∀ n, (∑ a, μ a * g n a) = 0) :
    Tendsto (fun n : ℕ => (∑ a, (μ a:ℂ) *
      Complex.exp (↑(g n a / Real.sqrt (n:ℝ)) * Complex.I))^n) atTop
      (nhds (Complex.exp (↑(-(∑ a, μ a * (f a)^2)/2) : ℂ))) := by
  simpa only [add_sub_cancel] using
    (Complex.tendsto_one_add_pow_exp_of_tendsto (char_step133 hm hg hc))

theorem finite_clt133 (hm : Law μ) (f : A → ℝ) (hc : (∑ a, μ a * f a) = 0) :
    Tendsto (fun n : ℕ => (∑ a, (μ a:ℂ) *
      Complex.exp (↑(f a / Real.sqrt (n:ℝ)) * Complex.I))^n) atTop
      (nhds (Complex.exp (↑(-(∑ a, μ a * (f a)^2)/2) : ℂ))) :=
  moving_clt133 (g:=fun _ => f) hm (fun _ => tendsto_const_nhds) (fun _ => hc)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.phase_taylor133
#print axioms PaperB.Overlap107.char_step133
#print axioms PaperB.Overlap107.moving_clt133
#print axioms PaperB.Overlap107.finite_clt133
