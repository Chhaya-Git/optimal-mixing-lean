module
public import Shift86
public import Increment86
public import Ratio86
public import Lower86

@[expose] public section
noncomputable section
namespace PaperB.Draw84
open Real

/-- Simultaneous finite bounds for the derivative ratio and the
increment when one further name is required. -/
theorem finite_ratio {Q d j : ℕ} (hQ : 2 ≤ Q) (hd : Q ≤ d) (hj : j < Q)
    (ht : (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q ≤ 1/20) :
    let a := (1-1/(Q:ℝ))^d
    let t := (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q
    let b := cover (1/(Q:ℝ)) d (j+1)
    let V := cover (1/((Q:ℝ)-1)) (d-1) j
    0 < b ∧ b ≤ V ∧ V ≤ (1+10*t)*b ∧
      log (cover (1/(Q:ℝ)) d j) - log b ∈ Set.Icc a (a*(1+10*t)) := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by linarith
  have hx : 0 < (1:ℝ)-1/Q := sub_pos.mpr ((div_lt_one hq0).mpr (by linarith))
  have ha := pow_pos hx d
  have hat : (1-1/(Q:ℝ))^d ≤ (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q := by
    rw [mul_comm (d:ℝ),mul_div_assoc]
    have hd1 : (1:ℝ) ≤ d/(Q:ℝ) := (one_le_div hq0).mpr (by exact_mod_cast hd)
    exact (pow_le_pow_of_le_one hx.le (by simp) (Nat.sub_le d 1)).trans
      (le_mul_of_one_le_right (by positivity) hd1)
  induction j using Nat.strong_induction_on with
  | ind j ih =>
  have hprev : j ≠ 0 → cover (1/((Q:ℝ)-1)) (d-1) (j-1) ≤ 2*cover (1/(Q:ℝ)) d j := by
    intro hj0
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    obtain ⟨hb,_,hr,_⟩ := ih k (Nat.lt_succ_self _) (by omega)
    exact hr.trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) hb.le)
  obtain ⟨hB,hU,hs⟩ := shift_log hQ hd hj hprev
  have hdiff := cover_sub_succ (ne_of_lt (sub_pos.mp hx)) d j
  have hh : 1/(Q:ℝ)/(1-1/Q) = 1/((Q:ℝ)-1) := by
    have h1 : 0 < (Q:ℝ)-1 := by linarith
    field_simp
  rw [hh] at hdiff
  have heq : cover (1/(Q:ℝ)) d (j+1) = cover (1/(Q:ℝ)) d j -
      (1-1/(Q:ℝ))^d * cover (1/((Q:ℝ)-1)) d j := by linarith only [hdiff]
  obtain ⟨hlo,hup⟩ := ratio_lower hQ hd hj
  obtain ⟨hr,hu⟩ := ratio_step ha.le hat ht hB hU hup hs heq
  have hm := miss_next (by positivity : 0 ≤ 1/(Q:ℝ)) d j
    (by rw [mul_one_div]; exact (div_le_one hq0).mpr (by exact_mod_cast hj))
  have hbu := le_of_mul_le_mul_left (hm.trans_eq hdiff) ha
  have hb : 0 < cover (1/(Q:ℝ)) d (j+1) := by
    have hz : 0 < (↑(j+1 : ℕ):ℝ)/Q := by positivity
    exact (exact_tangent (Nat.succ_pos j) hj hQ (le_trans hj hd) hz
      ((div_le_one hq0).mpr (by exact_mod_cast hj))).2.1
  exact ⟨hb,hlo,hr,increment_log ha.le hat ht hB hb hbu hu heq⟩

end PaperB.Draw84
#print axioms PaperB.Draw84.finite_ratio
