module
public import Main109
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! The last integration in (keep). Subtract the retained exponentials
before applying the mean value theorem, so no uniform replacement of
their derivatives is necessary. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

theorem integrate111 {A : Type*} (D : Finset A) (base slope : A → ℝ)
    {F G : ℝ → ℝ} {c e : ℝ} (hc : 0 ≤ c)
    (hcont : ContinuousOn F (Set.Icc 0 1))
    (hd : ∀ u ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (G u) u)
    (hb : ∀ u ∈ Set.Ioo (0:ℝ) 1,
      G u ≤ c*(∑ a ∈ D, exp (base a + u*slope a)*slope a) + e) :
    F 1 ≤ F 0 + c*(∑ a ∈ D, exp (base a + slope a)) + e := by
  let A₀ (a : A) (u : ℝ) := exp (base a + u*slope a)
  let T (u : ℝ) := c * ∑ a ∈ D, A₀ a u
  let E (u : ℝ) := c * ∑ a ∈ D, A₀ a u * slope a
  have hT (u) : HasDerivAt T (E u) u := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum (A:=A₀)
    intro a _
    simpa only [A₀,id_eq,one_mul] using
      (((hasDerivAt_id' u).mul_const (slope a)).const_add (base a)).exp
  have ht : Continuous T := continuous_iff_continuousAt.mpr (fun u => (hT u).continuousAt)
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope (fun z => F z - T z) (fun z => G z - E z)
    (show (0:ℝ) < 1 by norm_num) (hcont.sub ht.continuousOn)
    (fun z hz => (hd z hz).fun_sub (hT z))
  have h₀ : 0 ≤ T 0 := mul_nonneg hc (sum_nonneg fun _ _ => (exp_pos _).le)
  have h₁ : T 1 = c*(∑ a ∈ D, exp (base a + slope a)) := by simp only [T,A₀,one_mul]
  have h₂ : G u ≤ E u + e := hb u hu
  simp only [sub_zero,div_one] at h
  linarith only [h₀,h₁,h₂,h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.integrate111

