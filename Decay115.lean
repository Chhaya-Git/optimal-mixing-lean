module
public import Histogram115

@[expose] public section

/-! For fixed degree and alphabets, the two histogram factors are
polynomial in the vertex count. Any fixed positive gap therefore
suffices, also along a subsequence of admissible sizes. -/
noncomputable section
namespace PaperB.Overlap107
open Real Filter

def loss115 (A B d n : ℕ) : ℝ := ((n:ℝ)+1)^A * ((n:ℝ)*(d:ℝ)+1)^B

theorem loss_decay115 (A B d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => loss115 A B d n * exp (-(n:ℝ)*δ)) atTop (nhds 0) := by
  have he : exp (-δ) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hδ)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (A+B) (exp_pos _).le he).const_mul
    ((2:ℝ)^A*((d:ℝ)+1)^B)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => ?_) ?_
  · unfold loss115
    positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ)+1 ≤ 2*n := by linarith only [hn']
  have h₂ : (n:ℝ)*d+1 ≤ ((d:ℝ)+1)*n := by linarith only [hn']
  have hs : loss115 A B d n ≤ (2:ℝ)^A * ((d:ℝ)+1)^B * (n:ℝ)^(A+B) := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ A)
      (pow_le_pow_left₀ (by positivity) h₂ B) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow,mul_pow,pow_add]
    ring
  rw [neg_mul,←mul_neg,exp_nat_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

theorem normalized_decay115 {A B d : ℕ} {C δ : ℝ} {W : ℕ → ℝ} {L : Filter ℕ}
    (hL : L ≤ atTop) (hδ : 0 < δ) (hw : ∀ᶠ n in L, 0 ≤ W n)
    (hb : ∀ᶠ n in L, W n ≤ loss115 A B d n * exp ((n:ℝ)*(C-δ))) :
    Tendsto (fun n : ℕ => exp (-(n:ℝ)*C)*W n) L (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((loss_decay115 A B d hδ).mono_left hL) ?_ ?_
  · exact hw.mono fun _ h => mul_nonneg (exp_pos _).le h
  filter_upwards [hb] with n hn
  refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,←exp_add]
  congr 2
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.loss_decay115
#print axioms PaperB.Overlap107.normalized_decay115
