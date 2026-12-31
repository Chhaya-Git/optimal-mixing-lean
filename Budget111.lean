module
public import Support111
public import Deriv111
public import Product111

@[expose] public section

/-! Keep the full signed initial cost in the derivative estimate.
The quotient by the path probability is justified at every parameter. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {a : Cell q} {t : Cell q → ℝ}

def logRatio111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ) (u : ℝ) :=
  log (chance (d:=d) (valid a) (mix111 t u)) - log ((Draw84.p d (q-1))^2)

def logSlope111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ) (u : ℝ) :=
  marked111 (d:=d) (valid a) t u / chance (d:=d) (valid a) (mix111 t u)

theorem ratio_deriv111 {u : ℝ}
    (h : 0 < chance (d:=d) (valid a) (mix111 t u)) :
    HasDerivAt (logRatio111 d a t) (logSlope111 d a t u) u :=
  ((marked_deriv111 (d:=d) (valid a) t u).log h.ne').sub_const _

theorem Profile.initial111 (D : Profile x P) (ha : 0 < cell x a) :
    logRatio111 d a (tilted x P a) 0 ≤ 0 := by
  have ht : Law (tilted x P a) := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  refine sub_nonpos.mpr (log_le_log (D.path_pos111 ha (Set.left_mem_Icc.mpr zero_le_one)) ?_)
  rw [mix111_zero]
  exact product_cover111 ht a

def price111 (a : Cell q) (t : Cell q → ℝ) :=
  tol q/q * ((largeCells t).card:ℝ) + (tol q * Mzero a t + √q * deltaSq t)

def DerivativeBudget111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ) : Prop :=
  ∃ S : Finset (Cell q), (∀ b ∈ S, GoodCell t (tol q) b) ∧
   ∀ u ∈ Set.Ioo (0:ℝ) 1, logSlope111 d a t u + logRatio111 d a t 0 ≤
      (1+tol q) * (∑ b ∈ S, exp (base111 d t b + u*slope111 d t b)*slope111 d t b)
        + price111 a t

theorem Profile.of_derivative111 (D : Profile x P) (ha : 0 < cell x a)
    (h : DerivativeBudget111 d a (tilted x P a)) : PathInput111 d a (tilted x P a) := by
  let t := tilted x P a
  obtain ⟨S,hS,hb⟩ := h
  refine ⟨S, logRatio111 d a t, logSlope111 d a t, price111 a t - logRatio111 d a t 0,
    hS,?_,?_,?_,?_,?_⟩
  · rw [logRatio111,mix111_one]
    exact (log_div (D.hit_pos a ha).ne' (pow_ne_zero 2 D.p_pos.ne')).symm
  · rw [add_sub_cancel]
    exact le_rfl
  · intro u hu
    exact (ratio_deriv111 (D.path_pos111 ha hu)).continuousAt.continuousWithinAt
  · intro u hu
    exact ratio_deriv111 (D.path_pos111 ha (Set.Ioo_subset_Icc_self hu))
  · intro u hu
    dsimp only [t]
    linarith only [hb u hu]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ratio_deriv111
#print axioms PaperB.Overlap107.Profile.initial111
#print axioms PaperB.Overlap107.Profile.of_derivative111

