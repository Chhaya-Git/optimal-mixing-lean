module
public import Rate139
public import Draw139
public import Stationary139

@[expose] public section

/-! Contract the Hamming Lipschitz constant under one ordinary heat-bath update. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V C : Type} [Fintype V] [Fintype C] {G : Network V} {d : ℕ}

theorem heat139 (hr : ∀ x, (G.nb x).card = d)
    (hn : 0 < Fintype.card V) (hd : 2*d < Fintype.card C)
    {L : ℝ} (hL : 0 ≤ L) {f : G.State C → ℝ} (hf : lip139 L f) :
    lip139 (decay139 d (Fintype.card V) * L) (G.heat f) := by
  intro s t
  have h := (abs_sum_le_sum_abs _ (univ : Finset V)).trans (sum_le_sum fun x _ => draw139 hr hd hL hf s t x)
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,card_univ,←sum_div,diff_sum139 hr] at h
  rw [Network.heat,Network.heat,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  apply le_trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))
  rw [mul_sub,mul_left_comm L (Fintype.card V:ℝ)]
  exact decays139 hn hd hL (ham_nn139 s t)

omit [Fintype C] in
theorem flag_lip139 (A : Finset (G.State C)) : lip139 1 (flag139 A) := by
  intro s t
  by_cases h : s = t
  · rw [h,sub_self,abs_zero,one_mul]
    exact ham_nn139 _ _
  rw [one_mul]
  apply le_trans _ (ham_one139 h)
  unfold flag139
  split_ifs <;> norm_num

theorem iter139 (hr : ∀ x, (G.nb x).card = d)
    (hn : 0 < Fintype.card V) (hd : 2*d < Fintype.card C)
    (A : Finset (G.State C)) (k : ℕ) :
    lip139 (decay139 d (Fintype.card V) ^ k) (G.heat^[k] (flag139 A)) := by
  induction k with
  | zero => simpa using flag_lip139 A
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact heat139 hr hn hd (pow_nonneg (exp_pos _).le _) ih

end PaperB.Overlap107
#print axioms PaperB.Overlap107.heat139
#print axioms PaperB.Overlap107.flag_lip139
#print axioms PaperB.Overlap107.iter139
