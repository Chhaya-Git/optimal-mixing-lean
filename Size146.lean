module
public import Defs144

@[expose] public section

/-! Integer and probability bounds for the number of reserved vertices. -/
noncomputable section
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1400000

theorem size146 {d n r : ℕ} {ℓ : ℝ} (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ)
    (hn : (d:ℝ)^6 ≤ n) (hr : r = ⌈(n:ℝ)/exp (ℓ/4)⌉₊) :
    0 < d ∧ 4*(d+1) ≤ n ∧ 2*d ≤ r ∧ 100 ≤ r ∧ (n:ℝ) ≤ r*exp (ℓ/4) ∧
    100*(d:ℝ)^2 ≤ r ∧ exp (-0.05*ℓ*r) ≤ (d:ℝ)/n := by
  have hd' : 100 ≤ (d:ℝ) := by linarith only [hd,hl,add_one_le_exp ℓ]
  have hp : 0 < (d:ℝ) := by linarith only [hd']
  have hu : 1 ≤ (d:ℝ) := by linarith only [hd']
  have hpos : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hsize : (n:ℝ) ≤ r*exp (ℓ/4) := by
    rw [hr]
    exact (div_le_iff₀ (exp_pos _)).mp (Nat.le_ceil _)
  have hrd : (n:ℝ) ≤ r*(d:ℝ) := hsize.trans
    (mul_le_mul_of_nonneg_left (by rw [hd,exp_le_exp]; linarith only [hl]) (Nat.cast_nonneg _))
  have hnn : 4*((d:ℝ)+1) ≤ n := by
    have hh := pow_le_pow_right₀ hu (by decide : 2 ≤ 6)
    linarith only [mul_le_mul_of_nonneg_right hd' hp.le,hd',hh,hn]
  have hb : 100*(d:ℝ)^2 ≤ r := by
    apply le_of_mul_le_mul_right _ hp
    have hh := pow_le_pow_right₀ hu (by decide : 4 ≤ 6)
    linarith only [mul_le_mul_of_nonneg_right hd' (pow_nonneg hp.le 3),hh,hn,hrd]
  have hs : 2*(d:ℝ) ≤ r := by
    linarith only [mul_le_mul_of_nonneg_right hd' hp.le,hb,hp]
  have ht : 100 ≤ (r:ℝ) := by linarith only [hs,hd']
  refine ⟨Nat.cast_pos.mp hp,by exact_mod_cast hnn,by exact_mod_cast hs,
    by exact_mod_cast ht,hsize,hb,?_⟩
  have he : (r:ℝ) ≤ exp (0.05*ℓ*r) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) r),ht]
  rw [neg_mul,neg_mul,exp_neg,←one_div,div_le_div_iff₀ (exp_pos _) hpos,one_mul,mul_comm]
  exact hrd.trans (mul_le_mul_of_nonneg_right he hp.le)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.size146
