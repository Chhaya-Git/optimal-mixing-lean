module
public import Main137

@[expose] public section

/-! Degree-uniform elementary estimates for the large palette contraction. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d n q : ℕ}

def decay139 (d n : ℕ) := exp (-1/(((d:ℝ)+1)*n))

def error139 (d n k : ℕ) := (n:ℝ)*exp (-(k:ℝ)/(((d:ℝ)+1)*n))

theorem fraction139 (hd : 2*d < q) :
    1/((d:ℝ)+1) ≤ 1-(d:ℝ)/((q:ℝ)-d) := by
  have hd' : (d:ℝ)+1 ≤ (q:ℝ)-d := by
    have h : 2*(d:ℝ)+1 ≤ q := by exact_mod_cast (show 2*d+1 ≤ q by omega)
    linarith only [h]
  have hb : (d:ℝ)/((q:ℝ)-d) ≤ d/((d:ℝ)+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hd'
  have he : (1:ℝ)/((d:ℝ)+1) + d/((d:ℝ)+1) = 1 := by
    rw [←add_div,add_comm,div_self (by positivity)]
  linarith only [he,hb]

theorem decays139 (hn : 0 < n) (hd : 2*d < q) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    ((n:ℝ)*(L*D) - L*D + L*(((d:ℝ)*D)/((q:ℝ)-d)))/n ≤ decay139 d n * L * D := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (fraction139 hd) (mul_nonneg hL hD)
  have he := Real.add_one_le_exp (-1/(((d:ℝ)+1)*n))
  calc
    _ ≤ (1 - (1/((d:ℝ)+1))/n)*L*D := by
      rw [div_le_iff₀ hn']
      have he' : (1 - (1/((d:ℝ)+1))/n)*L*D*n = n*(L*D) - L*D*(1/((d:ℝ)+1)) := by
        field_simp
      rw [he']
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h]
    _ ≤ _ := by
      have hh : 1 - (1/((d:ℝ)+1))/n ≤ decay139 d n := by
        unfold decay139
        apply le_trans _ he
        apply le_of_eq
        field_simp
        ring
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hL) hD

theorem exp_pow139 (d n k : ℕ) :
    decay139 d n ^ k * n = error139 d n k := by
  rw [decay139,←Real.exp_nat_mul,error139,mul_comm]
  congr 2
  ring

theorem vanishes139 (d : ℕ) (hn : 0 < n) :
    Tendsto (error139 d n) atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-1/(((d:ℝ)+1)*n))).le
    (Real.exp_lt_one_iff.mpr (by exact div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  simpa only [exp_pow139,zero_mul] using (show Tendsto
    (fun k : ℕ => decay139 d n ^ k * n) atTop (nhds (0*(n:ℝ))) from h.mul_const (n:ℝ))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.fraction139
#print axioms PaperB.Overlap107.decays139
#print axioms PaperB.Overlap107.exp_pow139
#print axioms PaperB.Overlap107.vanishes139
