module
public import Main131

@[expose] public section

/-! Exact expansion of the pairing weight about equal cell populations.
Empty cells have a finite contribution and require no extra hypothesis. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1700000

def offset132 (u : ℝ) (j : ℕ) := (j:ℝ)/u-1

theorem offset_eq132 {u : ℝ} (hu : 0 < u) (j : ℕ) :
    u*((1+offset132 u j)*log (1+offset132 u j) - offset132 u j) =
      (j:ℝ)*log (j:ℝ) - (j:ℝ)*log u - j + u := by
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · simp [offset132]
  have h : 1+offset132 u j = (j:ℝ)/u := by unfold offset132; ring
  rw [h,log_div (Nat.cast_pos.mpr hj).ne' hu.ne',offset132]
  field_simp
  ring

theorem expand132 {B : Type} [Fintype B] {m : ℕ} (hm : 0 < m) {M : ℝ} (hM : 0 < M)
    (hB : 2*(Fintype.card B:ℝ) = M) (k : B → ℕ) (hk : ∑ b, k b = m) :
    let u := 2*(m:ℝ)/M
    Real.log (M^m * ((2:ℝ)^m * m.factorial * (∏ b, ((k b).factorial:ℝ)) / (2*m).factorial)) =
      (∑ b, (u*((1+offset132 u (k b))*Real.log (1+offset132 u (k b)) -
        offset132 u (k b)) + corr120 (k b))) - Real.log 2/2 + rem120 m - rem120 (2*m) := by
  intro u
  have hu : 0 < u := by unfold u; positivity
  have he : (Fintype.card B:ℝ)*u = m := by
    unfold u
    rw [←mul_div_assoc, div_eq_iff hM.ne',←hB]
    ring
  have hlog : log u = log (2*(m:ℝ)) - log M := log_div (by positivity) hM.ne'
  have hp : 0 < ∏ b, ((k b).factorial:ℝ) := prod_pos fun b _ =>
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [log_mul (pow_pos hM _).ne' (by positivity),log_pow,factorial120 hm k hk]
  simp only [offset_eq132 hu,sum_add_distrib,sum_sub_distrib,←sum_mul,
    ←Nat.cast_sum,hk,sum_const,card_univ,nsmul_eq_mul,he,hlog]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.offset_eq132
#print axioms PaperB.Overlap107.expand132
