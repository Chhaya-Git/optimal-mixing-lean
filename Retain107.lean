module
public import RetainStep107
public import TiltCells107

@[expose] public section

/-! Sum the retained exponentials. The comparison to the aligned
overlap is used off the exceptional cells only. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ} {a : Cell q}
    {r ε : ℝ} {v : Cell q → ℝ}

theorem retained_exp (H : Balanced x) (hq : (200:ℝ) ≤ q) (hr : 300 ≤ r)
    (hd : (d:ℝ) = r*q) (hε : 4/(q:ℝ) ≤ ε) (hsmall : ε ≤ 1/100) (hscale : r*ε ≤ 1)
    (hdiag : ∀ i ∈ J x, 99/100 ≤ R x i i)
    (hv : Law v) (hs : ∀ b, 0 < v b → 0 < ref x a b)
    (D : Finset (Cell q)) (hD : ∀ b ∈ D, GoodCell (tilt v (ref x a)) ε b) :
    (∑ b ∈ D, keepExp d (tilt v (ref x a)) b) ≤
      exp (-r)*exp (3*r*ε)*((1+1000/(q:ℝ))*(dev x - 1/4 *
        ((∑ i ∈ (J x)ᶜ, rowS x i) + ∑ i ∈ J x, (1-R x i i)))) +
      144*exp (-r)*((q:ℝ)-1)*hell v (ref x a)/ε^2 := by
  let t := tilt v (ref x a)
  let E := D.filter fun b => ε < |((q:ℝ)-1)*t b - R x b.1 b.2|
  have ht : Law t := tilt_law hv hs
  have hp : 0 < (q:ℝ) := by linarith only [hq]
  have hpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hQ : (4:ℝ) ≤ q := by linarith only [hq]
  have hn : (E.card:ℝ) ≤ 48*((q:ℝ)-1)*hell v (ref x a)/ε^2 := by
    refine tilt_count_near hv (ref_law H a) hs D (fun b => R x b.1 b.2)
      (by linarith only [hq]) hpos (fun b hb => ((hD b hb).local_bound ht hq hsmall).1)
      (fun b hb => (ref_scaled H hQ (hD b hb).compatible).1) (fun b hb => ?_)
    refine (ref_scaled H hQ (hD b hb).compatible).2.trans ?_
    rw [show 4/(q:ℝ) = 2*(2/(q:ℝ)) by ring] at hε
    linarith only [hε]
  have hE : E ⊆ D := filter_subset _ _
  rw [←sum_sdiff hE]
  refine add_le_add ?_ ?_
  · have hc (b) (hb : b ∈ D \ E) :
        1/100 ≤ R x b.1 b.2 ∧ keepExp d t b ≤
          exp (-r)*exp (3*r*ε)*exp (-r*(1-R x b.1 b.2)) := by
      obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
      exact (hD b hb).close ht hr hd hsmall
        (le_of_not_gt fun h => hb' (mem_filter.mpr ⟨hb,h⟩))
    refine (sum_le_sum (s:=D \ E) fun b hb => (hc b hb).2).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left
      (cell_exp H hq hr hdiag (D \ E) (fun b hb => (hc b hb).1)) (by positivity)
  · refine (sum_le_sum (s:=E) fun b hb => (hD b (hE hb)).price ht hq hr hd hsmall hscale).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.retained_exp
