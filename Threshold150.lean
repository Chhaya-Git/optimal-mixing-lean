module
public import Main149

@[expose] public section

/-! At the lower-colour endpoint the annealed colouring rate is smaller than
any fixed positive multiple of the frozen-core penalty. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter

def penalty150 (d q : ℕ) : ℝ :=
  ((1 - q * log (d:ℝ)/(d:ℝ))/5)^2 * d/(q:ℝ)^2

theorem pen_pos150 {d q : ℕ} (hd : 0 < d) (hq : 2 ≤ q)
    (hr : log (d:ℝ)+10 ≤ (d:ℝ)/q) : 0 < penalty150 d q := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hz : 0 < 1 - q * log (d:ℝ)/(d:ℝ) := by
    rw [sub_pos,div_lt_iff₀ hd']
    linarith only [(le_div_iff₀ hq').mp hr, hq']
  unfold penalty150
  positivity

theorem wins150 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, 2 ≤ q → log (d:ℝ)+10 ≤ (d:ℝ)/q →
      (d:ℝ)/q ≤ 2*log (q:ℝ) → (2*(q:ℝ)-1)*log q - 2 ≤ (d:ℝ) →
      allRate148 d q < c*penalty150 d q := by
  have hl : Tendsto (fun d : ℕ => log (d:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_ge_atTop (10^36:ℝ)),
    hl.eventually (eventually_gt_atTop (675/c))] with d hd hlarge hcost
  intro q hq hr hu hnear
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : 0 < (q:ℝ) := by linarith only [hq2]
  have hl' : 0 < log (d:ℝ) := by linarith only [hlarge]
  have hqd : (q:ℝ) ≤ d := by
    have h1 : 1 ≤ (d:ℝ)/q := by linarith only [hr,hl']
    simpa only [one_mul] using (le_div_iff₀ hq').mp h1
  have hlog := log_le_log (div_pos hd' hq')
    (hu.trans (mul_le_mul_of_nonneg_left (log_le_log hq' hqd) (by norm_num : (0:ℝ) ≤ 2)))
  rw [log_div hd'.ne' hq'.ne',log_mul (by norm_num : (2:ℝ) ≠ 0) hl'.ne'] at hlog
  have hlow : 4/5 * log (d:ℝ) ≤ log (q:ℝ) := by
    linarith only [hlog,log_small141 hlarge,hlarge,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hgap : 1/15 ≤ (1 - q * log (d:ℝ)/(d:ℝ))/5 := by
    have h3 : (q:ℝ) * log d / (d:ℝ) ≤ 2/3 := by
      rw [div_le_iff₀ hd']
      linarith only [hnear,log_le_sub_one_of_pos hq',hq2,
        mul_le_mul_of_nonneg_left hlow hq'.le, mul_le_mul_of_nonneg_left hlarge hq'.le]
    linarith only [h3]
  have hcq : 675 * (q:ℝ) < c * d := by
    have hh : 675/c < (d:ℝ)/q := by linarith only [hcost, hr]
    rw [div_lt_div_iff₀ hc hq'] at hh
    rwa [mul_comm c]
  apply lt_of_le_of_lt (near_zero148 hq hnear)
  calc
    _ < c * (((1:ℝ)/15)^2 * d/(q:ℝ)^2) := by
      field_simp
      linarith only [hcq]
    _ ≤ c * penalty150 d q := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hgap 2) hd'.le

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pen_pos150
#print axioms PaperB.Overlap107.wins150
