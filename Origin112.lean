module
public import StartCost112
public import MissingControl112
public import IterateScale112

@[expose] public section

/-! Discharge the origin and singleton bounds at the transition scale. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q} {t : Cell q → ℝ}

theorem Scale.ratios112 (H : Scale (d+1) q ℓ r) {p : Fin q → ℝ} (hp : Law p) (i : Fin q) :
    RatioControl111 d p i (retained112 i p) ((q:ℝ)-1) (tol q)
      (lineFactor111 q ℓ) (lineFactor111 q ℓ) :=
  H.ratio_control112 hp (retained_sub112 i p) (retained_good112 i p) (retained_bad112 i p)

theorem Scale.start112 (H : Scale d q ℓ r) (ht : Law t)
    (hpos : 0 < chance (d:=d) (cover111 (retained112 a.1 (lineRow t))
      (retained112 a.2 (lineCol t))) (mix111 t 0)) :
    subsetRatio111 d (retained112 a.1 (lineRow t)) (retained112 a.2 (lineCol t)) t 0 ≤
      tol q/2 * Mzero a t := by
  let I := retained112 a.1 (lineRow t)
  let J := retained112 a.2 (lineCol t)
  have hd : 0 < d := by
    exact Nat.cast_pos.mp (show (0:ℝ) < d by linarith only [H.dp,H.qp])
  have hI := needs_row_bound112 ht I hd
  have hJ : chance (d:=d) (needs111 J) (lineCol t) ≤ Draw84.p d (max 1 J.card) :=
    needs_row_bound112 (transpose_law111 ht) J hd
  have h₁ := axis_nn112 (lineRow_law ht) d I
  have h₂ := axis_nn112 (col_law111 ht) d J
  rw [mix111_zero,cover_factor111] at hpos
  have h := mul_le_mul hI hJ h₂ (h₁.trans hI)
  have h₃ := log_le_log hpos h
  have hh := (hpos.trans_le h).ne'
  rw [log_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at h₃
  rw [subsetRatio111,mix111_zero,cover_factor111,log_pow]
  push_cast
  have hu := H.retain_deck112 (lineRow_law ht) a.1
  have hv := H.retain_deck112 (col_law111 ht) a.2
  unfold I J at h₃
  unfold Mzero
  unfold lineCost111 at hu hv
  linarith only [hu,hv,h₃]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.ratios112
#print axioms PaperB.Overlap107.Scale.start112
