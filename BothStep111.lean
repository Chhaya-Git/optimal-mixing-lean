module
public import BothExtra111

@[expose] public section

/-! A sufficient finite comparison for a good cell. The two coverage
tests on the right use the same law. Only the number of samples and
the requirement sets change. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d N : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}
variable {ℓ r u : ℝ} {b : Cell q}

theorem Scale.extra_room111 (H : Scale d q ℓ r) :
    1+12/(q:ℝ) ≤ (1+tol q/3)*(1-exp (-10*ℓ)) := by
  have hp := H.qp
  have he : exp (-10*ℓ) ≤ 1/(q:ℝ) := by
    rw [←le_log_iff_exp_le (by positivity),log_div one_ne_zero hp.ne',log_one]
    linarith only [H.loghi,H.big]
  have h : 48/(q:ℝ) ≤ tol q := by
    unfold tol
    rw [←log_le_log_iff (by positivity) (by positivity),log_div (by norm_num) hp.ne',
      log_rpow hp]
    linarith only [H.big,H.loglo,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 48)]
  have hc := mul_le_mul_of_nonneg_right H.tol_bounds.2.1 (exp_pos (-10*ℓ)).le
  rw [show 48/(q:ℝ) = 48*(1/(q:ℝ)) by ring] at h
  rw [show 12/(q:ℝ) = 12*(1/(q:ℝ)) by ring]
  linarith only [he,h,hc,show 0 < 1/(q:ℝ) by positivity]

theorem Scale.pattern_extra111 (H : Scale (d+1) q ℓ r) (ht : Law t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : GoodCell t (tol q) b)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (hN : 64*ℓ ≤ N) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
    (1+tol q/3)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*
      covChance111 (mix111 t u) (d+N) (I.erase b.1) (J.erase b.2) := by
  have hq : (12:ℝ) ≤ q := by linarith only [H.many]
  have h₁ := (pattern_good111 ht hu hb H.tol_bounds.2.1 hq d hI hJ).2
  have h₂ := H.rem_extra111 ht hu hb I J hN
  have hn := remCover_nn111 (mix_law111 ht hu) d I J b
  have he := exp_pos (base111 (d+1) t b + u*slope111 (d+1) t b)
  have h₃ : 0 ≤ 1+tol q/3 := by linarith only [H.tol_bounds.1]
  refine h₁.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right H.extra_room111 he.le) hn) ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_nonneg h₃ he.le)]

theorem Scale.pattern_sufficient111 (H : Scale (d+1) q ℓ r) (ht : Law t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : GoodCell t (tol q) b)
    (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (hN : 64*ℓ ≤ N)
    (hc : covChance111 (mix111 t u) (d+N) (I.erase b.1) (J.erase b.2) ≤
      (1+tol q/3)*covChance111 (mix111 t u) (d+1) I J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
    (1+tol q)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*
      covChance111 (mix111 t u) (d+1) I J := by
  have h := H.pattern_extra111 ht hu hb hI hJ hN
  have h₀ := H.tol_bounds.1.le
  have h₁ : (1+tol q/3)^2 ≤ 1+tol q := by
    linarith only [h₀,mul_le_mul_of_nonneg_left H.tol_bounds.2.1 h₀]
  let E := exp (base111 (d+1) t b + u*slope111 (d+1) t b)
  let C := covChance111 (mix111 t u) (d+1) I J
  have he : 0 ≤ E := (exp_pos _).le
  have hc' : 0 ≤ C := cov_nn111 (mix_law111 ht hu) _ _ _
  refine h.trans ?_
  calc
    _ ≤ (1+tol q/3)*E*((1+tol q/3)*C) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (1+tol q/3)^2*E*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ he) hc'

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.extra_room111
#print axioms PaperB.Overlap107.Scale.pattern_extra111
#print axioms PaperB.Overlap107.Scale.pattern_sufficient111
