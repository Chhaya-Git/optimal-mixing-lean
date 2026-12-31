module
public import Taylor132
public import Window132
public import Expand132

@[expose] public section

/-! Uniform quadratic approximation to the contribution of one cell
whose central population grows linearly with the number of vertices. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1800000

theorem cell132 {a M η : ℝ} (ha : 0 < a) (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |offset132 (a*n) j| ≤ M*window117 n →
      let u := a*(n:ℝ)
      let x := offset132 u j
      |(u*((1+x)*Real.log (1+x)-x)+corr120 j) -
        (u*x^2/2 + Real.log (2*Real.pi*u)/2)| < η := by
  have h₁ := window_tendsto117.eventually
    (gt_mem_nhds (show (0:ℝ) < min (1/2) (η/6) / M by positivity))
  have h₂ := cubic132.const_mul (10*a*M^3)
  rw [mul_zero] at h₂
  filter_upwards [eventually_gt_atTop 0,
    h₁,
    h₂.eventually (gt_mem_nhds (show 0 < η/3 by positivity)),
    uniform_rem132 (half_pos ha) (show 0 < η/3 by positivity)] with n hn hm' hc hr
  have hm := (lt_div_iff₀ hM).mp hm'
  rw [mul_comm] at hm
  intro j hj u x
  have hu : 0 < u := by unfold u; positivity
  have hx : |x| ≤ 1/2 := hj.trans (lt_min_iff.mp hm).1.le
  have huj : 1+x = (j:ℝ)/u := by change 1+((j:ℝ)/u-1) = _; ring
  have hlow : a/2*n ≤ (j:ℝ) := by
    have h : 1/2 ≤ (j:ℝ)/u := by linarith only [huj,(abs_le.mp hx).1]
    have hl := (le_div_iff₀ hu).mp h
    unfold u at hl
    linarith only [hl]
  have hjp : 0 < (j:ℝ) := lt_of_lt_of_le (by positivity) hlow
  have hlog := log_bound132 hx
  rw [huj,log_div hjp.ne' hu.ne'] at hlog
  have hlog' : |log (j:ℝ) - log u| < 2*η/3 := by
    have hxx : |x| < η/6 := lt_of_le_of_lt hj (lt_min_iff.mp hm).2
    linarith only [hlog,hxx]
  have ht := mul_le_mul_of_nonneg_left (taylor132 hx) hu.le
  have hterr : u * |(1+x)*log (1+x)-x-x^2/2| < η/3 := by
    refine ht.trans_lt ?_
    calc
      _ ≤ u * (10 * (M*window117 n)^3) := by gcongr
      _ = (10*a*M^3) * ((n:ℝ)*(window117 n)^3) := by unfold u; ring
      _ < _ := hc
  rw [←abs_of_pos hu,←abs_mul] at hterr
  rw [corr120,log_mul (by positivity) hu.ne']
  have hi := abs_lt.mp (hr j hlow)
  have hh := abs_lt.mp hlog'
  have ht' := abs_lt.mp hterr
  exact abs_lt.mpr ⟨by linarith only [hi.1,hh.1,ht'.1], by linarith only [hi.2,hh.2,ht'.2]⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cell132
