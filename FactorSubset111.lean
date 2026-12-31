module
public import FactorSlope111
public import Require111

@[expose] public section

/-! At the starting product law, any pair of coverage requirements
factors, and any pair of exact missing sets factors as well. The
singleton contraction is a covariance even if the requirements do
not include every permitted colour. -/
noncomputable section
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {q : ℕ} {t : Cell q → ℝ}

theorem cover_factor111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) :
    chance (d:=d) (cover111 I J) (product111 t) =
      chance (d:=d) (needs111 I) (lineRow t) * chance (d:=d) (needs111 J) (lineCol t) :=
  chance_factor111 t _ _ _ (fun _ _ => Iff.rfl)

theorem pattern_factor111 (d : ℕ) (I J A B : Finset (Fin q)) (t : Cell q → ℝ) :
    chance (d:=d) (pattern111 I J A B) (product111 t) =
      chance (d:=d) (fun w => lack111 I w = A) (lineRow t) *
      chance (d:=d) (fun w => lack111 J w = B) (lineCol t) :=
  chance_factor111 t _ _ _ (fun _ _ => Iff.rfl)

def singletonLine111 (d : ℕ) (I : Finset (Fin q)) (p : Fin q → ℝ) (i : Fin q) :=
  chance (d:=d) (fun w => lack111 I w = {i}) p

def singletonRatio111 (d : ℕ) (I : Finset (Fin q)) (p : Fin q → ℝ) (i : Fin q) :=
  singletonLine111 d I p i / chance (d:=d+1) (needs111 I) p

theorem pattern_cov111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) :
    (∑ b, change111 t b * chance (d:=d) (pattern111 I J {b.1} {b.2}) (product111 t)) =
      cov111 t (singletonLine111 d I (lineRow t)) (singletonLine111 d J (lineCol t)) := by
  simp_rw [pattern_factor111]
  exact change_cov111 t (singletonLine111 d I (lineRow t)) (singletonLine111 d J (lineCol t))

theorem pattern_ratio_cov111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) :
    (∑ b, change111 t b * chance (d:=d) (pattern111 I J {b.1} {b.2}) (product111 t)) /
      chance (d:=d+1) (cover111 I J) (product111 t) =
      cov111 t (singletonRatio111 d I (lineRow t)) (singletonRatio111 d J (lineCol t)) := by
  rw [cover_factor111,←change_cov111,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [pattern_factor111,mul_div_assoc,singletonRatio111,singletonRatio111,div_mul_div_comm]
  rfl

theorem pattern_bound111 (d : ℕ) (I J : Finset (Fin q)) (ht : Law t) (v w : ℝ) :
    2 * |(∑ b, change111 t b * chance (d:=d) (pattern111 I J {b.1} {b.2}) (product111 t)) /
      chance (d:=d+1) (cover111 I J) (product111 t)| ≤
      err111 (lineRow t) (singletonRatio111 d I (lineRow t)) v +
      err111 (lineCol t) (singletonRatio111 d J (lineCol t)) w := by
  rw [pattern_ratio_cov111]
  exact abs_cov111 ht _ _ v w

theorem pattern_delta111 (d : ℕ) (I J : Finset (Fin q)) (ht : Law t) (v w : ℝ) :
    ((∑ b, change111 t b * chance (d:=d) (pattern111 I J {b.1} {b.2}) (product111 t)) /
      chance (d:=d+1) (cover111 I J) (product111 t))^2 ≤ deltaSq t *
        ((∑ i, (singletonRatio111 d I (lineRow t) i - v)^2) *
         ∑ j, (singletonRatio111 d J (lineCol t) j - w)^2) := by
  rw [pattern_ratio_cov111]
  exact cov_delta111 ht _ _ v w

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cover_factor111
#print axioms PaperB.Overlap107.pattern_factor111
#print axioms PaperB.Overlap107.pattern_cov111
#print axioms PaperB.Overlap107.pattern_ratio_cov111
#print axioms PaperB.Overlap107.pattern_bound111
#print axioms PaperB.Overlap107.pattern_delta111
