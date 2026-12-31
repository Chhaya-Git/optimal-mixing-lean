module
public import EqualRatio108
public import TailScale111

@[expose] public section

/-! Dropping one colour and redistributing its whole mass, keeping
the dependence on the finite coupon parameter from the spacing proof. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

open Draw84

theorem uniform_step112 (hq : 2 ≤ q) (hd : q ≤ d)
    (ht : (d:ℝ)*(1-1/(q:ℝ))^(d-1)/q ≤ 1/20) :
    log (p d (q-1)) - log (p d q) ≤ 4*((d:ℝ)*(1-1/(q:ℝ))^(d-1)/q) := by
  let t := (d:ℝ)*(1-1/(q:ℝ))^(d-1)/q
  change t ≤ 1/20 at ht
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
  have hi' := mul_le_mul ha (show 1+10*t ≤ 2 by linarith)
    (by linarith only [ha,pow_nonneg hv d]) (by linarith only [ha,pow_nonneg hv d])
  unfold p
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  unfold t at *
  linarith only [hs,hi,hi']

theorem decay112 {r y : ℝ} (hr : 1 ≤ r) (hy : r ≤ y) :
    y*exp (-y) ≤ r*exp (-r) := by
  have h := add_one_le_exp (y-r)
  have hx : y ≤ r * exp (y-r) := by
    have he : 1 ≤ exp (y-r) := by linarith only [h,hy]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr he)]
  refine (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,←exp_add,show y-r + -y = -r by ring]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.uniform_step112
#print axioms PaperB.Overlap107.decay112
