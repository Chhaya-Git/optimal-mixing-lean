module
public import Main147
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! Herbst's argument on a finite probability space. The logarithmic
moment generating function has slope equal to the mean at zero. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset Filter Flags
open scoped Topology
set_option maxHeartbeats 1600000

theorem slope149 {H D : ℝ → ℝ} {C : ℝ} (hz : H 0 = 0)
    (hd : ∀ s, HasDerivAt H (D s) s)
    (h : ∀ s, 0 < s → D s * s - H s ≤ C * s^2) (t : ℝ) (ht : 0 < t) :
    H t ≤ t * D 0 + C * t^2 := by
  let A (u : ℝ) := H u / u
  let B (u : ℝ) := (D u * u - H u) / u^2
  have hA (u : ℝ) (hu : 0 < u) : HasDerivAt A (B u) u := by
    simpa only [mul_one] using (hd u).fun_div (hasDerivAt_id' u) hu.ne'
  have hbound (s : ℝ) (hs : 0 < s) (hst : s < t) : A t ≤ A s + C*(t-s) := by
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope A B hst
      (fun z hz => (hA z (hs.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hA z (hs.trans hz.1))
    have hp := hs.trans hu.1
    have hb : B u ≤ C := (div_le_iff₀ (pow_pos hp 2)).mpr (h u hp)
    rw [he,div_le_iff₀ (sub_pos.mpr hst)] at hb
    linarith only [hb]
  have hlim : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 (D 0)) := by
    simpa only [slope_fun_def_field,hz,sub_zero] using
      ((hd 0).tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0:ℝ)))
  have hz' : Tendsto (fun u : ℝ => u) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht' : A t ≤ D 0 + C*(t-0) := by
    refine ge_of_tendsto (hlim.add ((tendsto_const_nhds (x:=C)).mul
      ((tendsto_const_nhds (x:=t)).sub hz'))) ?_
    filter_upwards [self_mem_nhdsWithin, hz'.eventually (gt_mem_nhds ht)] with s hs hst
    exact hbound s hs hst
  unfold A at ht'
  linarith only [(div_le_iff₀ ht).mp ht']

theorem herbst149 {Ω : Type} [Fintype Ω] (p F : Ω → ℝ)
    (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) {C : ℝ}
    (h : ∀ t : ℝ, ent p (fun s => exp (t * F s)) ≤
      C * t^2 * tot p (fun s => exp (t * F s))) (t : ℝ) (ht : 0 < t) :
    log (tot p (fun s => exp (t * F s))) ≤ t * tot p F + C * t^2 := by
  let M (u : ℝ) := tot p (fun s => exp (u * F s))
  let D (u : ℝ) := ∑ s, p s * (exp (u * F s) * F s)
  have hM (u : ℝ) : 0 < M u := by
    have hne : (univ : Finset Ω).Nonempty := by
      by_contra! he
      simp [he] at hs
    exact sum_pos (fun s _ => mul_pos (hp s) (exp_pos _)) hne
  have h0 : M 0 = 1 := by simp [M,tot,hs]
  have hd (u : ℝ) : HasDerivAt M (D u) u := by
    refine HasDerivAt.fun_sum (u:=univ) (A:=fun s z => p s * exp (z * F s))
      (A':=fun s => p s * (exp (u * F s) * F s)) ?_
    intro s _
    simpa only [one_mul] using (((hasDerivAt_id' u).mul_const (F s)).exp.const_mul (p s))
  have hD (u : ℝ) : HasDerivAt (fun z => log (M z)) (D u / M u) u :=
    (hd u).log (hM u).ne'
  have hD0 : D 0 / M 0 = tot p F := by simp [D,tot,h0]
  rw [←hD0]
  refine slope149 (by simp [h0]) hD ?_ t ht
  intro u _
  have he : ent p (fun s => exp (u * F s)) = D u * u - M u * log (M u) := by
    rw [ent,plog]
    refine congrArg (fun r => r - M u * log (M u)) ?_
    unfold D
    rw [sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [plog,log_exp]
    ring
  have hb := h u
  rw [he] at hb
  change D u / M u * u - log (M u) ≤ C * u^2
  rw [div_mul_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ (hM u)]
  change D u * u - M u * log (M u) ≤ C * u^2 * M u at hb
  linarith only [hb]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.slope149
#print axioms PaperB.Overlap107.herbst149
