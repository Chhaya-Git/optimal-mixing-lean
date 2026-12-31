module
public import DeltaRef107

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q : ℕ} {t w v : Cell q → ℝ} {x : Fin q → Fin q → ℝ} {a : Cell q}

theorem delta_bound (H : Balanced x) (hq : (200:ℝ) ≤ q) (a : Cell q)
    (hv : Law v) (hs : ∀ b, 0 < v b → 0 < ref x a b)
    (hh : hell v (ref x a) ≤ 1/√q) :
    deltaSq (tilt v (ref x a)) ≤
      2000*(dev x/(q:ℝ)^2) + 13000*(hell v (ref x a)/√q) := by
  let t := tilt v (ref x a)
  let w := ref x a
  let p (b : Cell q) := flatLine a.1 b.1 * flatLine a.2 b.2
  have hp : 0 < (q:ℝ) := by linarith
  have hc (j) : lineCol w j ≤ 2/(q:ℝ) := by
    have h := sum_le_sum (s:=univ) fun i _ => ref_upper H hq a (i,j)
    simp only [cell,←mul_sum,H.col] at h
    exact h.trans (by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by norm_num) hp.le)
  have hh' : hell t w ≤ 3/2*hell v w := tilt_hell_sharp hv (ref_law H a) hs
  have hs' : hell t w ≤ 2/√q := by
    rw [show (2:ℝ)/√q = 2*(1/√q) by ring]
    change hell v w ≤ _ at hh
    linarith only [hh,hh',hell_nonneg v w]
  obtain ⟨hcol,hd⟩ := tilt_distance (tilt_law hv hs) (ref_law H a) (by linarith) hc hs'
  have h := delta_product t (flatLine a.1) (flatLine a.2) (flat_props hq _).1
    (flat_props hq _).1 hcol (flat_props hq _).2
  have ht : distSq t p ≤ 2*distSq t w+2*distSq w p := by
    unfold distSq
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    linarith only [sq_nonneg (t b-2*w b+p b)]
  have hw : distSq w p ≤ 4*(dev x/(q:ℝ)^2) :=
    (ref_distance H hq a).trans_eq (by ring)
  have htw : distSq t w ≤ 30*(hell v w/√q) :=
    hd.trans ((mul_le_mul_of_nonneg_left hh' (by positivity)).trans_eq (by ring))
  have hd₀ : 0 ≤ dev x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  change deltaSq t ≤ 2000*(dev x/(q:ℝ)^2) + 13000*(hell v w/√q)
  change deltaSq t ≤ 3*(1+64+2)*distSq t p at h
  linarith only [h,ht,hw,htw,div_nonneg hd₀ (sq_nonneg (q:ℝ)),
    div_nonneg (hell_nonneg v w) (sqrt_nonneg (q:ℝ))]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.delta_bound
