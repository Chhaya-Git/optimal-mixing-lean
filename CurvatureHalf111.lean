module
public import Curvature111

@[expose] public section

/-! When only the endpoint is needed, the linear slope bound costs K/2.
This version needs no sign assumption on K. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)}
variable {H : ℝ → ℝ} {K : ℝ}

theorem curvature_endpoint111
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (fun v => marked111 (d:=d) (cover111 I J) t v) (H u) u)
    (hp : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 < chance (d:=d) (cover111 I J) (mix111 t u))
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1, H u ≤ K * chance (d:=d) (cover111 I J) (mix111 t u)) :
    subsetRatio111 d I J t 1 ≤ subsetRatio111 d I J t 0 + subsetSlope111 d I J t 0 + K/2 := by
  let L := subsetRatio111 d I J t
  let S := subsetSlope111 d I J t
  let F (u : ℝ) := L u - (u*u)*(K/2)
  have hf (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt F (S u-K*u) u := by
    have h : HasDerivAt (fun v : ℝ => (v*v)*(K/2)) (K*u) u := by
      rw [show K*u = (1*u+u*1)*(K/2) by ring]
      exact ((hasDerivAt_id' u).fun_mul (hasDerivAt_id' u)).mul_const _
    exact (subset_deriv111 (hp u hu)).fun_sub h
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope F (fun u => S u - K*u) zero_lt_one
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => hf u (Set.Ioo_subset_Icc_self hu))
  simp only [F,L,S,sub_zero,div_one,one_mul,zero_mul] at h
  linarith only [h,curvature_linear111 hd hp hb (Set.Ioo_subset_Icc_self hu)]

theorem Profile.path_curvature111 {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ}
    (D : Profile x P) {a : Cell q} (ha : 0 < cell x a)
    (hI : I ⊆ univ.erase a.1) (hJ : J ⊆ univ.erase a.2)
    (hd : ∀ u ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (fun v => marked111 (d:=d) (cover111 I J) (tilted x P a) v) (H u) u)
    (hb : ∀ u ∈ Set.Icc (0:ℝ) 1,
      H u ≤ K * chance (d:=d) (cover111 I J) (mix111 (tilted x P a) u))
    (hprice : subsetRatio111 d I J (tilted x P a) 0 + subsetSlope111 d I J (tilted x P a) 0 +
      K/2 ≤ price111 a (tilted x P a)) :
    PathInput111 d a (tilted x P a) := by
  have hp := fun u hu => D.cover_path_pos111 ha hI hJ (u:=u) hu
  have hc := (D.gain_le_subset111 ha hI hJ).trans ((curvature_endpoint111 hd hp hb).trans hprice)
  refine ⟨∅,fun _ => gain x P a,fun _ => 0,0,by simp,rfl,?_,continuousOn_const,?_,?_⟩
  · rw [add_zero]
    exact hc
  · exact fun u _ => hasDerivAt_const u _
  · simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.curvature_endpoint111
#print axioms PaperB.Overlap107.Profile.path_curvature111
