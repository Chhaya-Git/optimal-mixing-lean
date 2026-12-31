module
public import Tail111
public import InitialPair111

@[expose] public section

/-! A sufficient local test for the small-cell case of the isolation
bound. Its hypotheses involve one-axis probabilities and a comparison
of two ordinary coverage experiments after deleting at most four lines. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {a : Cell q} {t : Cell q → ℝ} {I J : Finset (Fin q)} {g h R τ L B : ℝ}

/-- Here d is the number of unmarked draws in the second derivative.
The original number of draws is d+2. -/
structure SmallTest111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ)
    (I J : Finset (Fin q)) (g h R τ L B : ℝ) : Prop where
  size : 1 < (q:ℝ)
  eps : 0 < τ
  upper : τ ≤ 1
  lip : 0 ≤ L
  bound : 0 ≤ B
  factor : 0 ≤ R
  rows : RatioControl111 (d+1) (lineRow t) a.1 I ((q:ℝ)-1) τ L B
  cols : RatioControl111 (d+1) (lineCol t) a.2 J ((q:ℝ)-1) τ L B
  lines : ∀ u ∈ Set.Icc (0:ℝ) 1, SmallLines111 d I J (mix111 t u) g h
  compare : ∀ u ∈ Set.Icc (0:ℝ) 1, DeletePair111 d I J (mix111 t u) R
  start : subsetRatio111 (d+2) I J t 0 ≤ tol q/2 * Mzero a t
  linear : ((d:ℝ)+2)/2 * ((72*L^2 + 36*B^2/τ^2)/((q:ℝ)-1)) ≤ tol q/2
  quadratic : ((d:ℝ)+2) * ((d:ℝ)+1) * 2 * R * tailCost111 q g h ≤ √q

theorem tilt_compat111 (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ)
    (a b : Cell q) (hp : 0 < tilted x P a b) : compat a b := by
  by_contra he
  simp [tilted,tilt,ref,he] at hp

theorem SmallTest111.cost (H : SmallTest111 d a t I J g h R τ L B) (ht : Law t)
    (hs : ∀ b, 0 < t b → compat a b) :
    subsetRatio111 (d+2) I J t 0 + subsetSlope111 (d+2) I J t 0 +
      bend111 d t g h R / 2 ≤ price111 a t := by
  have hm : 0 ≤ Mzero a t := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have hv : 0 ≤ deltaSq t := sum_nonneg fun _ _ => sq_nonneg _
  have ht₀ : 0 ≤ tol q := by unfold tol; positivity
  have ht₁ : 0 ≤ tol q/q * ((largeCells t).card:ℝ) := by positivity
  have h₀ := initial_mzero111 ht hs H.size H.eps H.upper H.lip H.bound H.rows H.cols
  rw [Nat.cast_succ,show (d:ℝ)+1+1 = (d:ℝ)+2 by ring] at h₀
  have h₁ := (le_abs_self _).trans (h₀.trans (mul_le_mul_of_nonneg_right H.linear hm))
  have h₂ := mul_le_mul_of_nonneg_right H.quadratic hv
  unfold bend111 price111
  linarith only [ht₁,H.start,h₁,h₂]

theorem small_path111 {Q : Cell q → (Fin (d+2) → Cell q) → ℝ}
    (D : Profile x Q) (ha : 0 < cell x a)
    (H : SmallTest111 d a (tilted x Q a) I J g h R τ L B) :
    PathInput111 (d+2) a (tilted x Q a) := by
  have ht : Law (tilted x Q a) := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  refine D.path_curvature111 ha H.rows.sub H.cols.sub
    (fun u _ => curvature_deriv111 ht I J u) ?_ (H.cost ht (tilt_compat111 x Q a))
  exact fun u hu => (le_abs_self _).trans
    (small_bend111 ht hu (H.lines u hu) H.factor (H.compare u hu))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tilt_compat111
#print axioms PaperB.Overlap107.SmallTest111.cost
#print axioms PaperB.Overlap107.small_path111
