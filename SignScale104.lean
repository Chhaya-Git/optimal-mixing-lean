module
public import Setup104
public import GrowSignScale102v103

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real ScaleF50 Steps103
set_option maxHeartbeats 1800000
variable {n d q : ℕ}

theorem zone_order104 {K : ℝ} (hq : zone104 n d q K) : (q:ℝ) ≤ d := by
  have hl : 1 ≤ (d:ℝ)/q := by linarith only [hq.2.1,hq.1.data.hl]
  simpa only [one_mul] using (le_div_iff₀ hq.1.hq).mp hl

theorem sign_scale104 {K : ℝ} (hq : zone104 n d q K) :
    0 ≤ base d q ∧ exp (-base d q) ≤ (1/2)^d/(q:ℝ) ∧
    (Steps103.steps n d (log d) = 1 ∨ base d q*(2*(↑(4*d^2:ℕ):ℝ)*(Steps103.steps n d (log d))) ≤ n*log q) := by
  have H := hq.1.data
  have hp := H.hℓ
  have hd := H.hd
  have hn := H.hn
  have hc : log d ≤ (q:ℝ) := by linarith only [hq.1.large,hp]
  have hq₀ := hp.trans_le hc
  have ha : 1 ≤ log q := (le_log_iff_exp_le hq₀).mpr (by linarith only [hc,H.hl,exp_one_lt_d9])
  have hu := zone_order104 hq
  have ht : base d q ≤ 2*d := by
    unfold base
    linarith only [mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) hd.le,log_le_sub_one_of_pos hq₀,hu]
  refine ⟨add_nonneg (mul_nonneg hd.le (log_nonneg (by norm_num)))
    (le_trans zero_le_one ha),?_,?_⟩
  · rw [base,neg_add,exp_add,exp_neg,exp_neg,exp_nat_mul,
      exp_log (by norm_num : (0:ℝ) < 2),exp_log hq₀,one_div,inv_pow,div_eq_mul_inv]
  by_cases h : Steps103.steps n d (log d) = 1
  · exact Or.inl h
  right
  have hj : 0 < Steps103.steps n d (log d) := by unfold Steps103.steps; omega
  have hs : 2*(4*d^2)*Steps103.steps n d (log d) ≤ 4*(4*d^2)*(Steps103.steps n d (log d)-1) := by
    rw [mul_comm 2 (4*d^2),mul_comm 4 (4*d^2),mul_assoc (4*d^2) 2,mul_assoc (4*d^2) 4]
    exact Nat.mul_le_mul_left (4*d^2) (show 2*Steps103.steps n d (log d) ≤ 4*(Steps103.steps n d (log d)-1) by omega)
  have he := (Nat.cast_le (α:=ℝ)).mpr hs |>.trans (Steps103.budget H)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at he
  refine le_trans (mul_le_mul ht he (by positivity) (by positivity)) ?_
  refine le_trans ?_ (le_mul_of_one_le_right hn.le ha)
  unfold Density103.fraction
  field_simp
  linarith [le_self_pow₀ (by linarith [H.hl] : 1 ≤ (log d)) (by decide : 10 ≠ 0),H.hl]

theorem coef104 {K : ℝ} (hq : zone104 n d q K) :
    Explicit72.coef n q d (log d) (steps n d (log d)) ≤ 10^12*(d:ℝ)^3*(log d)^11 := by
  have H := hq.1.data
  have hn := hq.1.size
  have hd := H.hd
  have hl := H.hℓ
  have hn' := H.hn
  have hp : 0 < (q:ℝ) := hq.1.hq
  have hj : 0 < (steps n d (log d):ℝ) := by unfold steps; positivity
  have he := zone_order104 hq
  have hr := log_le_log hp he
  have hs : (n:ℝ)*log q/(steps n d (log d):ℝ) ≤ 16*(d:ℝ)^3*(log d)^11 := by
    rw [div_le_iff₀ hj]
    linarith only [mul_le_mul_of_nonneg_left hr hn'.le,
      mul_le_mul_of_nonneg_right (steps_bound H hn).1 hl.le]
  have ho := Steps103.one H hn
  have ht : 1 ≤ (d:ℝ)^3*(log d)^11 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [H.high,H.hl])) (one_le_pow₀ (by linarith only [H.hl]))
  have hlog : 0 ≤ Real.log q := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ q from hq.1.colors))
  unfold Explicit72.coef
  rw [div_le_iff₀ (by norm_num)]
  linarith only [hs,ht,mul_le_mul_of_nonneg_left ho
    (show 0 ≤ (n:ℝ)*log q/(steps n d (log d):ℝ)+2 by positivity)]



end PaperB.Redraw93
#print axioms PaperB.Redraw93.zone_order104
#print axioms PaperB.Redraw93.sign_scale104
#print axioms PaperB.Redraw93.coef104
