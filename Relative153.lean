module
public import Half153

@[expose] public section

/-! At exactly the pointwise tolerance in the authors' statement the half-sum total variation distance is at most half that tolerance. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q m n a b : ℕ}
variable {V : Type} [Fintype V] {G : Network V} {k : ℕ} {η : ℝ}

theorem relative153 (h : accuracy G q η k) (s : G.State (Fin q)) :
    half153 s k ≤ η/2 := by
  have : Nonempty (G.State (Fin q)) := ⟨s⟩
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ ∑ t : G.State (Fin q), η * G.uniform t := by
      refine sum_le_sum fun t _ => ?_
      have hp := G.uniform_pos t
      have hh := mul_le_mul_of_nonneg_right (h s t) hp.le
      have he (z : ℝ) : |z / G.uniform t - 1| * G.uniform t = |z-G.uniform t| := by
        conv_lhs => rhs; rw [←abs_of_pos hp]
        rw [←abs_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
      rw [he] at hh
      exact hh
    _ = η := by rw [←mul_sum,G.uniform_sum,mul_one]

theorem relative_event153 (hn : 0 < Fintype.card V) (h : accuracy G q η k) :
    tv151 G q (η/2) k := (tv_iff153 hn).mpr (relative153 h)

theorem large_half153 (hr : ∀ x, (G.nb x).card = d) (hn : 0 < Fintype.card V)
    (hq : 2*d < q) (s : G.State (Fin q)) (k : ℕ) :
    half153 s k ≤ Fintype.card V * exp (-(k:ℝ)/(((d:ℝ)+1)*Fintype.card V)) :=
  (tv_iff153 hn).mp (fun y A => distance139 hr hn (by simpa) k y A) s

theorem large_time153 (hr : ∀ x, (G.nb x).card = d) (hn : 0 < Fintype.card V)
    (hq : 2*d < q) (he : 0 < η)
    (hk : ((d:ℝ)+1)*Fintype.card V*log ((Fintype.card V:ℝ)/η) ≤ k) :
    tv151 G q η k := by
  have hp : 0 < (Fintype.card V:ℝ) := by exact_mod_cast hn
  have h : log ((Fintype.card V:ℝ)/η) ≤ k / (((d:ℝ)+1)*Fintype.card V) :=
    (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le hk)
  apply (tv_iff153 hn).mpr
  intro s
  refine (large_half153 hr hn hq s k).trans ?_
  rw [neg_div]
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) hp.le)
  rw [exp_neg,exp_log (by positivity),inv_div,mul_div_cancel₀ _ hp.ne']

end PaperB.Overlap107
#print axioms PaperB.Overlap107.relative153
#print axioms PaperB.Overlap107.relative_event153
#print axioms PaperB.Overlap107.large_half153
#print axioms PaperB.Overlap107.large_time153
