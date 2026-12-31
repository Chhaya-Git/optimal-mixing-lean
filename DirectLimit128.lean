module
public import Limit128

@[expose] public section

/-! Labelled tours contributing the leading term and the loss for
a pattern with one more prescribed edge than free vertices. -/
noncomputable section
namespace PaperB.Overlap107
open Filter
open scoped Topology
set_option maxHeartbeats 1800000

theorem direct_limit128 (d k : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) * ((d:ℝ)*(d-1))^k *
      (((n*d/2).descFactorial k : ℝ) *2^k / ((n*d).descFactorial (2*k) : ℝ)))
      (evenSizes115 d) (𝓝 (((d:ℝ)-1)^k)) := by
  by_cases h : k = 0
  · simp [h,tendsto_const_nhds]
  have hk : 2*(k:ℝ) ≠ 0 := by positivity
  have ha := (limit128 d k hd (Nat.pos_of_ne_zero h)).mul_const (2*(k:ℝ))
  rw [div_mul_cancel₀ _ hk] at ha
  refine ha.congr (fun n => ?_)
  rw [mul_right_comm,div_mul_cancel₀ _ hk]

theorem loss_limit128 (d k : ℕ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (n:ℝ)^k *
      (((n*d/2).descFactorial (k+1) : ℝ) *2^(k+1) / ((n*d).descFactorial (2*(k+1)) : ℝ)))
      (evenSizes115 d) (𝓝 0) := by
  have hmul (n : ℕ) : n ≤ n*d := Nat.le_mul_of_pos_right n hd
  have hm : Tendsto (fun n : ℕ => n*d) atTop atTop :=
    tendsto_atTop_mono hmul tendsto_id
  have hh : Tendsto (fun n : ℕ => n*d/2) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (2*m)] with n hn
    exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
      ((Nat.mul_comm m 2).le.trans (hn.trans (hmul n)))
  have h := (((falling128 (k+1)).comp hh).div
    ((falling128 (2*(k+1))).comp hm) one_ne_zero).mul
      (tendsto_const_div_atTop_nhds_zero_nat (1/(d:ℝ)^(k+1)))
  rw [mul_zero] at h
  refine (h.mono_left (evenSizes115.le d)).congr' ?_
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (2*(k+1))).filter_mono (evenSizes115.le d)] with n he hn
  have hpos : 0 < n := by omega
  have hf : 0 < (n*d).descFactorial (2*(k+1)) :=
    Nat.descFactorial_pos.mpr (hn.trans (hmul n))
  have he' : ((n*d/2:ℕ):ℝ) = (n:ℝ)*d/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm]
    exact_mod_cast Nat.two_mul_div_two_of_even he
  simp only [Pi.div_apply,Function.comp_apply,he',Nat.cast_mul,pow_mul,mul_pow,div_pow]
  field_simp
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.direct_limit128
#print axioms PaperB.Overlap107.loss_limit128
