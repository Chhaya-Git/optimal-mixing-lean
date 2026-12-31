module
public import Main126

@[expose] public section

/-! Asymptotics of the number of ordinary cycles of fixed length. -/
noncomputable section
namespace PaperB.Overlap107
open Filter
open scoped Topology
set_option maxHeartbeats 1800000

theorem falling128 (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ)/(n:ℝ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))
    have h' := h.mul ih
    rw [sub_zero,one_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with n hnk hn
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hnk,pow_succ]
    field_simp

theorem limit128 (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) * ((d:ℝ)*(d-1))^k / (2*k) *
      (((n*d/2).descFactorial k : ℝ) *2^k / ((n*d).descFactorial (2*k) : ℝ)))
      (evenSizes115 d) (𝓝 (((d:ℝ)-1)^k/(2*k))) := by
  have hmul (n : ℕ) : n ≤ n*d := Nat.le_mul_of_pos_right n hd
  have hm : Tendsto (fun n : ℕ => n*d) atTop atTop :=
    tendsto_atTop_mono hmul tendsto_id
  have hh : Tendsto (fun n : ℕ => n*d/2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (2*m)] with n hn
    exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
      ((Nat.mul_comm m 2).le.trans (hn.trans (hmul n)))
  have h := (((falling128 k).mul ((falling128 k).comp hh)).div
    ((falling128 (2*k)).comp hm) one_ne_zero).mul_const (((d:ℝ)-1)^k/(2*k))
  rw [one_mul,div_one,one_mul] at h
  refine (h.mono_left (evenSizes115.le d)).congr' ?_
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (2*k)).filter_mono (evenSizes115.le d)] with n he hn
  have hpos : 0 < n := by omega
  have hf : 0 < (n*d).descFactorial (2*k) :=
    Nat.descFactorial_pos.mpr (hn.trans (hmul n))
  have he' : ((n*d/2:ℕ):ℝ) = (n:ℝ)*d/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm]
    exact_mod_cast Nat.two_mul_div_two_of_even he
  simp only [Pi.div_apply,Function.comp_apply,he',Nat.cast_mul,pow_mul,mul_pow,div_pow]
  field_simp
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.falling128
#print axioms PaperB.Overlap107.limit128
