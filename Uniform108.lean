module
public import Zero108
public import Hit107

@[expose] public section

/-! With both errors zero, every permitted letter has the same tilted
weight. Normalisation then determines the law on valid words. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
    {P : Cell q → (Fin d → Cell q) → ℝ}

theorem Profile.word_uniform (D : Profile x P) (hz : dev x = 0) (hh : hbar x P = 0)
    (a : Cell q) (hw : ∀ z, P a z = wordWeight (valid a) (tilted x P a) z /
      chance (d:=d) (valid a) (tilted x P a)) :
    ∀ z, P a z = if valid a z then
      1 / ((univ.filter (fun z : Fin d → Cell q => valid a z)).card:ℝ) else 0 := by
  obtain ⟨hx,hf⟩ := D.zero108 hz hh
  have hp : 0 < (q:ℝ) := by linarith only [size D.bal]
  have ha : 0 < cell x a := by rw [cell,hx]; positivity
  let c := (1/((q:ℝ)-1)^2)/affinity (ref x a) (ref x a)
  have hu (z : Fin d → Cell q) (h : valid a z) (i : Fin d) :
      tilted x P a (z i) = c := by
    rw [tilted, hf a, tilt, ←sq, sq_sqrt ((ref_law D.bal a).nn _),
       uniform_ref108 D.bal hx (h.1 i)]
  let C := (∏ _i : Fin d, c) / chance (d:=d) (valid a) (tilted x P a)
  have he (z : Fin d → Cell q) : P a z = if valid a z then C else 0 := by
    rw [hw, wordWeight]
    by_cases hv : valid a z
    · rw [ite_eq_left hv, ite_eq_left hv]
      exact congrArg (fun u => u / chance (d:=d) (valid a) (tilted x P a))
        (prod_congr rfl fun i _ => hu z hv i)
    · simp only [ite_eq_right hv,zero_div]
  let N := ((univ.filter (fun z : Fin d → Cell q => valid a z)).card : ℝ)
  have hn : N*C = 1 := by
    have h := (D.law a ha).total
    simp_rw [he] at h
    rw [←sum_filter,sum_const,nsmul_eq_mul] at h
    exact h
  have hn0 : N ≠ 0 := fun h => by rw [h,zero_mul] at hn; exact zero_ne_one hn
  have hc : C = 1/N := (eq_div_iff hn0).mpr ((mul_comm C N).trans hn)
  intro z
  rw [he, hc]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.word_uniform
