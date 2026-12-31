module
public import SmallScale111

@[expose] public section

/-! Source-level sufficient conditions in the absence of large cells. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {a : Cell q} {I J : Finset (Fin q)}

def lineFactor111 (q : ℕ) (ℓ : ℝ) := 10^4*ℓ^2/q

structure SmallInput111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ)
    (I J : Finset (Fin q)) (ℓ : ℝ) : Prop where
  rows : RatioControl111 (d+1) (lineRow t) a.1 I ((q:ℝ)-1) (tol q)
    (lineFactor111 q ℓ) (lineFactor111 q ℓ)
  cols : RatioControl111 (d+1) (lineCol t) a.2 J ((q:ℝ)-1) (tol q)
    (lineFactor111 q ℓ) (lineFactor111 q ℓ)
  rowcut : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q
  colcut : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q
  compare : ∀ u ∈ Set.Icc (0:ℝ) 1, DeletePair111 d I J (mix111 t u) 2
  start : subsetRatio111 (d+2) I J t 0 ≤ tol q/2 * Mzero a t

theorem SmallInput111.test (V : SmallInput111 d a t I J ℓ)
    (H : Scale (d+2) q ℓ r) (ht : Law t) (he : largeCells t = ∅) :
    SmallTest111 d a t I J (ℓ/100) (ℓ/30) 2 (tol q) (lineFactor111 q ℓ) (lineFactor111 q ℓ) := by
  have hf : 0 ≤ lineFactor111 q ℓ := by unfold lineFactor111; positivity
  have hℓ : 0 ≤ ℓ := by linarith only [H.lp]
  obtain ⟨hτ,hτ',_⟩ := H.tol_bounds
  refine ⟨by linarith only [H.many],hτ,hτ',hf,hf,by norm_num,V.rows,V.cols,
    ?_,V.compare,V.start,?_,H.quadratic111⟩
  · intro u hu
    refine ⟨by positivity,by positivity,?_,?_,?_⟩
    · rw [row_mix111 ht]
      exact fun i hi => H.row_lower111 ((lineRow_law ht).nn i) (V.rowcut i hi)
    · rw [col_mix111 ht]
      exact fun j hj => H.row_lower111 ((col_law111 ht).nn j) (V.colcut j hj)
    exact fun i hi j hj => H.cell_upper111 ht he i j (V.rowcut i hi) (V.colcut j hj) hu
  have h₁ := H.initial_price111 hf hf le_rfl le_rfl
  rw [Nat.cast_succ,show (d:ℝ)+1+1 = (d:ℝ)+2 by ring] at h₁
  exact h₁.trans (by linarith only [hτ])

theorem Profile.small_source111 {Q : Cell q → (Fin (d+2) → Cell q) → ℝ}
    (D : Profile x Q) (ha : 0 < cell x a)
    (H : Scale (d+2) q ℓ r) (he : largeCells (tilted x Q a) = ∅)
    (V : SmallInput111 d a (tilted x Q a) I J ℓ) :
    PathInput111 (d+2) a (tilted x Q a) := by
  have ht : Law (tilted x Q a) := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  exact small_path111 D ha (V.test H ht he)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.SmallInput111.test
#print axioms PaperB.Overlap107.Profile.small_source111
