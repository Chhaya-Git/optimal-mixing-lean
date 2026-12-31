module
public import Pair148

@[expose] public section

/-! The mean number of proper colourings is bounded by a polynomial times the all-colouring exponential rate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter EnsembleY50 SlotsBF50 GraphBM50
variable {d n q m : ℕ}

def expected148 (d q n : ℕ) :=
  graphMean115 d (fun (G : Network (Fin n)) (f : Fin n → Fin q) => G.proper f)

theorem budget148 (h : n*d = 2*m) :
    exp (budget (Fin q) m) = exp (q:ℝ) * loss115 0 q (2*d) n := by
  unfold budget ModeBE50.price loss115
  rw [Fintype.card_fin,←h]
  push_cast
  rw [pow_zero,one_mul,mul_add,mul_one,exp_add,exp_nat_mul,exp_log (by positivity)]
  ring_nf

theorem all_sum148 {V I : Type} [Fintype V] [Fintype I] (d : ℕ) {B : ℝ}
    (h : ∀ f : V → I, uniform d (fun G : Network V => G.proper f) ≤ B) :
    graphMean115 d (fun (G : Network V) (f : V → I) => G.proper f) ≤
      (Fintype.card I:ℝ)^Fintype.card V * B := by
  unfold graphMean115
  refine (sum_le_sum (s:=univ) (fun f _ => h f)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]

theorem expected_upper148 (hd : 0 < d) (hq : 2 ≤ q) (hn : 4*(d+1) ≤ n)
    (he : Even (n*d)) :
    expected148 d q n ≤ exp (4*(d:ℝ)^2+(q:ℝ)) * (loss115 0 q (2*d) n *
      exp ((n:ℝ)*(log (q:ℝ) + (d:ℝ)/2 * log (1-1/(q:ℝ))))) := by
  obtain ⟨m,hm⟩ := he
  rw [←two_mul] at hm
  refine (all_sum148 d (single148 hd hq hn hm)).trans_eq ?_
  rw [Fintype.card_fin,Fintype.card_fin,budget148 hm,exp_add,mul_add (n:ℝ),exp_add]
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hr : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hq')
  have hm' : (n:ℝ)*d = 2*m := by exact_mod_cast hm
  rw [←mul_assoc (n:ℝ) ((d:ℝ)/2),show (n:ℝ)*((d:ℝ)/2) = m by linarith only [hm'],
    exp_nat_mul,exp_log (by positivity),exp_nat_mul,exp_log hr]
  ring

theorem all_decay148 {r : ℝ} (hd : 0 < d) (hq : 2 ≤ q)
    (hr : log (q:ℝ)+(d:ℝ)/2*log (1-1/(q:ℝ)) < r) :
    Tendsto (fun n : ℕ => exp (-(n:ℝ)*r)*expected148 d q n) (evenSizes115 d) (nhds 0) := by
  have ht := ((loss_decay115 0 q (2*d) (sub_pos.mpr hr)).const_mul
    (exp (4*(d:ℝ)^2+(q:ℝ)))).mono_left (evenSizes115.le d)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le (graphMean_nn115 _ _)) ?_
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (4*(d+1))).filter_mono (evenSizes115.le d)] with n he hn
  refine (mul_le_mul_of_nonneg_left (expected_upper148 hd hq hn he) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, mul_left_comm (exp (-(n:ℝ)*r)) (loss115 _ _ _ _), ←exp_add]
  congr 3
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.budget148
#print axioms PaperB.Overlap107.all_sum148
#print axioms PaperB.Overlap107.expected_upper148
#print axioms PaperB.Overlap107.all_decay148
