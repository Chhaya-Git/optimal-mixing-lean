module
public import Reference107
public import TiltCompare107
public import CellExp107

@[expose] public section

/-! A retained exponential on good lines costs at most 3 exp(-r).
For accurate cells we instead use the overlap exponential. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1200000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ} {a b : Cell q}
    {r ε : ℝ} {t v : Cell q → ℝ}

def lineRow (t : Cell q → ℝ) (i : Fin q) := ∑ j, t (i,j)
def lineCol (t : Cell q → ℝ) (j : Fin q) := ∑ i, t (i,j)

structure GoodCell (t : Cell q → ℝ) (ε : ℝ) (b : Cell q) : Prop where
  heavy : 1/40 ≤ ((q:ℝ)-1)*t b
  row : |((q:ℝ)-1)*lineRow t b.1-1| ≤ ε
  col : |((q:ℝ)-1)*lineCol t b.2-1| ≤ ε

def keepExp (d : ℕ) (t : Cell q → ℝ) (b : Cell q) :=
  exp (-(d:ℝ)*(lineRow t b.1 + lineCol t b.2 - t b))

private lemma row_le_sum (ht : Law t) (b : Cell q) : t b ≤ lineRow t b.1 :=
  single_le_sum (f:=fun j => t (b.1,j)) (fun _ _ => ht.nn _) (mem_univ b.2)

lemma GoodCell.local_bound (h : GoodCell t ε b) (ht : Law t) (hq : (200:ℝ) ≤ q)
    (hsmall : ε ≤ 1/100) : ((q:ℝ)-1)*t b ≤ 2 ∧
    1-ε ≤ (q:ℝ) * (lineRow t b.1 + lineCol t b.2 - t b) := by
  have h₁ := row_le_sum ht b
  have h₂ : 0 ≤ lineCol t b.2 := sum_nonneg fun _ _ => ht.nn _
  have hn : 0 ≤ (q:ℝ)-1 := by linarith
  constructor
  · linarith only [hsmall,(abs_le.mp h.row).2,mul_le_mul_of_nonneg_left h₁ hn]
  · linarith only [h₂,h₁,(abs_le.mp h.col).1,mul_le_mul_of_nonneg_left h₁ hn]

lemma GoodCell.compatible (h : GoodCell (tilt v (ref x a)) ε b) : compat a b := by
  by_contra he
  have hz : tilt v (ref x a) b = 0 := by simp [tilt,ref,he]
  have hh := h.heavy
  rw [hz,mul_zero] at hh
  norm_num at hh

lemma GoodCell.price (h : GoodCell t ε b) (ht : Law t) (hq : (200:ℝ) ≤ q)
    (hr : 300 ≤ r) (hd : (d:ℝ) = r*q) (hsmall : ε ≤ 1/100) (hscale : r*ε ≤ 1) :
    keepExp d t b ≤ 3 * exp (-r) := by
  have hk := mul_le_mul_of_nonneg_left (h.local_bound ht hq hsmall).2
    (show 0 ≤ r by linarith only [hr])
  unfold keepExp
  rw [hd]
  refine le_trans (b:=exp (1 + -r)) (exp_le_exp.mpr (by linarith only [hk,hscale])) ?_
  rw [exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [exp_one_lt_d9]) (exp_pos _).le

lemma GoodCell.close (h : GoodCell t ε b) (ht : Law t)
    (hr : 300 ≤ r) (hd : (d:ℝ) = r*q) (hsmall : ε ≤ 1/100)
    {u : ℝ} (hu : |((q:ℝ)-1)*t b-u| ≤ ε) :
    1/100 ≤ u ∧ keepExp d t b ≤
      exp (-r)*exp (3*r*ε)*exp (-r*(1-u)) := by
  have hu' := (abs_le.mp hu).2
  have h₁ := row_le_sum ht b
  have h₂ : 0 ≤ lineCol t b.2 := sum_nonneg fun _ _ => ht.nn _
  have hk : 2-3*ε-u ≤ (q:ℝ)*(lineRow t b.1 + lineCol t b.2 - t b) := by
    linarith only [hu',h₁,h₂,(abs_le.mp h.row).1,(abs_le.mp h.col).1]
  refine ⟨by linarith only [hsmall,h.heavy,hu'],?_⟩
  unfold keepExp
  rw [hd,←exp_add,←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ r by linarith only [hr])]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.GoodCell.local_bound
#print axioms PaperB.Overlap107.GoodCell.compatible
#print axioms PaperB.Overlap107.GoodCell.price
#print axioms PaperB.Overlap107.GoodCell.close
