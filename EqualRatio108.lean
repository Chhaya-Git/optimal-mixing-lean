module
public import EqualRows108
public import Finite86

@[expose] public section

/-! Uniformly compare coverage on palettes of sizes Q and Q−2.
Only the simple finite hypothesis d ≥ 300 Q is used. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Draw84
set_option maxHeartbeats 1600000
variable {q d : ℕ}

private theorem small_slope (hq : 2 ≤ q) (hd : 300*q ≤ d) :
    (d:ℝ)*(1-1/(q:ℝ))^(d-1)/q ≤ 1/20 := by
  have hu : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  have hn : 1 ≤ d := by omega
  have hv : 0 ≤ 1-1/(q:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have hr : (300:ℝ) ≤ d/(q:ℝ) := (le_div_iff₀ hp).mpr (by exact_mod_cast hd)
  let r := (d:ℝ)/q
  have he : (1-1/(q:ℝ))^(d-1) ≤ exp (-(r-1)) := by
    have h : 1-1/(q:ℝ) ≤ exp (-(1/(q:ℝ))) := by linarith only [add_one_le_exp (-(1/(q:ℝ)))]
    refine (pow_le_pow_left₀ hv h (d-1)).trans ?_
    rw [←exp_nat_mul,Nat.cast_sub hn,Nat.cast_one,exp_le_exp]
    unfold r
    field_simp
    linarith
  have hh : 20*r ≤ exp (r-1) := by
    rw [show r-1 = (r-1)/2+(r-1)/2 by ring,exp_add,←sq]
    have h := pow_le_pow_left₀ (show 0 ≤ (r-1)/2+1 by unfold r;linarith only [hr])
      (add_one_le_exp ((r-1)/2)) 2
    have hs : 300 ≤ r := hr
    nlinarith only [h,hs,mul_le_mul_of_nonneg_right hs (show 0 ≤ r by linarith)]
  rw [mul_comm (d:ℝ),mul_div_assoc]
  change _ * r ≤ _
  refine (mul_le_mul_of_nonneg_right he (show 0 ≤ r by unfold r; positivity)).trans ?_
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  linarith only [hh]

theorem p_delete_one (hq : 2 ≤ q) (hd : 300*q ≤ d) :
    p d (q-1) ≤ 4/3 * p d q := by
  let t := (d:ℝ)*(1-1/(q:ℝ))^(d-1)/q
  have ht : t ≤ 1/20 := small_slope hq hd
  have hd' : q ≤ d := by omega
  have hj : q-1 < q := by omega
  have hprev : q-1 ≠ 0 → cover (1/((q:ℝ)-1)) (d-1) (q-1-1) ≤
      2*cover (1/(q:ℝ)) d (q-1) := by
    intro hn
    obtain ⟨h,_,h₁,_⟩ := finite_ratio hq hd' (show q-1-1 < q by omega) ht
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q-1)] at h h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (by change 1+10*t ≤ (2:ℝ); linarith) h.le)
  obtain ⟨hB,hU,hs⟩ := shift_log hq hd' hj hprev
  obtain ⟨hb,_,_,_,hi⟩ := finite_ratio hq hd' hj ht
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hb hi
  have hu : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  have hv : 0 ≤ 1-1/(q:ℝ) := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have ha : (1-1/(q:ℝ))^d ≤ t := by
    unfold t
    rw [mul_comm (d:ℝ),mul_div_assoc]
    refine (pow_le_pow_of_le_one hv (by simp) (Nat.sub_le d 1)).trans ?_
    exact le_mul_of_one_le_right (pow_nonneg hv _) ((one_le_div hp).mpr (by exact_mod_cast hd'))
  have hlog : log (4/3) ≥ 1/4 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(4/3)⁻¹)
    rw [log_inv] at h
    norm_num at h
    linarith
  unfold p
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one,←log_le_log_iff hU
    (mul_pos (by norm_num) hb),log_mul (by norm_num) hb.ne']
  have hi' := mul_le_mul (ha.trans ht)
    (show 1+10*t ≤ 3/2 by linarith) (by linarith only [ha,pow_nonneg hv d]) (by norm_num)
  unfold t at *
  linarith only [hs,hi,hi',ht,hlog]

theorem p_delete_two (hq : 4 ≤ q) (hd : 300*q ≤ d) :
    p d (q-3) ≤ 2*p d (q-1) := by
  have h₁ := p_delete_one (show 2 ≤ q-1 by omega) (show 300*(q-1) ≤ d by omega)
  have h₂ := p_delete_one (show 2 ≤ q-2 by omega) (show 300*(q-2) ≤ d by omega)
  change p d (q-2) ≤ _ at h₁
  change p d (q-3) ≤ _ at h₂
  linarith only [h₁,h₂,p_nonneg (show 0 < q-1 by omega) d]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.p_delete_one
#print axioms PaperB.Overlap107.p_delete_two
