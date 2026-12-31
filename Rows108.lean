module
public import Locate108
public import Exact108
public import Pay108
public import Other108

@[expose] public section

/-! Sum the two row estimates using the actual matched-column mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

def clipped (x : Fin q → Fin q → ℝ) (r : ℝ) :=
  ∑ i ∈ J x, min 1 (r*(1-R x i i))

def missing (x : Fin q → Fin q → ℝ) : ℝ := (J x)ᶜ.card

theorem diag108 (H : Balanced x) (i : Fin q) : 0 ≤ 1 - R x i i := by
  have hp : 0 < (q:ℝ) := by linarith only [size H]
  have h := single_le_sum (f:=x i) (fun j _ => H.nn i j) (mem_univ i)
  rw [H.row] at h
  apply sub_nonneg.mpr
  simpa only [R,mul_div_cancel₀ _ hp.ne'] using mul_le_mul_of_nonneg_left h hp.le

theorem clip_nn (B : Balanced x) (hr : 0 ≤ r) : 0 ≤ clipped x r :=
  sum_nonneg fun i _ => le_min zero_le_one (mul_nonneg hr (diag108 B i))

theorem clip_controls (B : Balanced x) (hr : 100 ≤ r) (ha : Aligned x) :
    (∑ i ∈ J x, (1-R x i i)) ≤ 1/100*clipped x r := by
  unfold clipped
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rcases le_total 1 (r*(1-R x i i)) with h|h
  · rw [min_eq_left h]
    linarith only [(ha.diagonal i).mp hi]
  rw [min_eq_right h]
  linarith only [mul_le_mul_of_nonneg_right hr (diag108 B i)]

theorem rows108 (B : Balanced x) (H : Scale d q ℓ r) (hr : 99/100*ℓ ≤ r)
    (ha : Aligned x) (hx : MassBound x) :
    (∑ i, (entropy (R x i) - r/2*(1 - ∑ j, (R x i j)^2))) ≤
      41/100*ℓ*missing x + 15/100*ℓ*clipped x r + q * exp (-(12/100)*ℓ^2) := by
  have hℓ : 0 ≤ ℓ := by linarith only [H.lp]
  have hb : ((J x)ᶜ.card:ℝ) ≤ (q:ℝ)^(9/10:ℝ) :=
    (le_add_of_nonneg_right (sum_nonneg (s:=J x) fun i _ => diag108 B i)).trans hx
  have hm := other_sum108 B H.big hr H.loghi hb
  have hδ := mul_le_mul_of_nonneg_left (clip_controls B (by linarith only [H.low]) ha) hℓ
  have step (i : Fin q) (hi : i ∈ J x) :
      entropy (R x i) - r/2*(1 - ∑ j, (R x i j)^2) ≤
        14/100*ℓ * min 1 (r*(1-R x i i)) + exp (-(12/100)*ℓ^2) :=
    (sub_le_self _ (mul_nonneg (by linarith only [H.low]) (row_deficit_nn B i))).trans
      (matched108 B ((ha.diagonal i).mp hi) H.big hr H.loghi)
  have ht := sum_le_sum step
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ht
  have hcard : ((J x).card:ℝ) ≤ q := by
    exact_mod_cast (show (J x).card ≤ q by simpa using (card_le_univ (J x)))
  rw [←sum_add_sum_compl (J x)]
  unfold missing clipped
  unfold clipped at hδ
  linarith only [hm,hδ,ht,mul_le_mul_of_nonneg_right hcard (exp_pos (-(12/100)*ℓ^2)).le]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.clip_controls
#print axioms PaperB.Overlap107.rows108

