module
public import Test87

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Real Finset PaperB.Draw84

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- If the number of required labels times the cutoff reaches d, it
is impossible to remove them all, since the removal test is strict. -/
theorem kept_nonempty (v : α → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = 1) (R : Finset α) {d : ℕ} {b : ℝ}
    (hd : 0 < d) (hh : (d:ℝ) ≤ R.card*b) :
    (R.filter (fun i => d*v i ≤ b)).Nonempty := by
  have hr : R.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul] at hh
    exact (not_lt_of_ge hh) (by exact_mod_cast hd)
  by_contra h
  have h1 : (∑ _i ∈ R, b) < ∑ i ∈ R, (d:ℝ)*v i :=
    sum_lt_sum_of_nonempty hr (fun i hi =>
      lt_of_not_ge (fun ht => h ⟨i,mem_filter.mpr ⟨hi,ht⟩⟩))
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at h1
  have h2 : ∑ i ∈ R, v i ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ R)
    (fun i _ _ => hv i)).trans_eq hs
  exact (not_lt_of_ge (mul_le_of_le_one_right (Nat.cast_nonneg d) h2)) (hh.trans_lt h1)

/-- Exponent relative to exact uniform full coverage. It is zero when
j, exterior mass and flexible mass are all zero. -/
def rowExponent (d Q : ℕ) (h j exterior flexible : ℝ) :=
  j * (stepCost d Q + scaleD d Q * (1+10*(scaleD d Q / Q)) / Q) -
    scaleD d Q * exterior - strength d Q h * flexible

/-- Finite version of the row test before taking logarithms. Covers
zero probabilities and arbitrary allocations inside the row. -/
theorem row_probability (v u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hs : ∑ i, v i = 1) (R : Finset α) {d Q : ℕ}
    (hr : R.card ≤ Q) (hQ : 2 ≤ Q) (hd : Q ≤ d) (ht : scaleD d Q / Q ≤ 1/20)
    {h : ℝ} (hh : 4 ≤ h) (hcut : (d:ℝ)/Q+h ≤ (d:ℝ)/4)
    (hwin : h*exp (4*h/3) ≤ (d:ℝ)/Q+h)
    (hsize : (d:ℝ) ≤ R.card*((d:ℝ)/Q+h)) :
    tiltedHit v u d R ≤ p d Q *
      exp (rowExponent d Q h ((Q:ℝ)-R.card) (1-∑ i ∈ R, v i) (∑ i ∈ R, u i)) := by
  have h0 : 0 < p d Q := by
    have hf := finite_ratio hQ hd (show Q-1 < Q by omega) ht
    rw [Nat.sub_add_cancel (show 1 ≤ Q by omega)] at hf
    exact hf.1
  by_cases hpos : 0 < tiltedHit v u d R
  · have hne := kept_nonempty v (fun i => (hu i).trans (hv i)) hs R
      (show 0 < d by omega) hsize
    have hlog := row_test v u hu hv hs R hr hQ hd ht hh hcut hwin hne hpos
    apply (log_le_log_iff hpos (mul_pos h0 (exp_pos _))).mp
    rw [log_mul h0.ne' (exp_pos _).ne',log_exp]
    unfold rowExponent
    exact hlog.trans_eq (by ring)
  · exact (le_of_not_gt hpos).trans (mul_pos h0 (exp_pos _)).le

/-- The alternative row test without testing flexible singletons. -/
theorem row_coverage (v : α → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = 1) (R : Finset α) {d Q : ℕ}
    (hr : R.card ≤ Q) (hQ : 2 ≤ Q) (hd : Q ≤ d) (ht : scaleD d Q / Q ≤ 1/20)
    {h : ℝ} (hh : 4 ≤ h) (hcut : (d:ℝ)/Q+h ≤ (d:ℝ)/4)
    (hwin : h*exp (4*h/3) ≤ (d:ℝ)/Q+h)
    (hsize : (d:ℝ) ≤ R.card*((d:ℝ)/Q+h)) :
    allHit v d R ≤ p d Q *
      exp (rowExponent d Q h ((Q:ℝ)-R.card) (1-∑ i ∈ R, v i) 0) := by
  have hu : ∀ _i : α, (0:ℝ) ≤ 0 := fun _ => le_rfl
  have hrw := row_probability v (fun _ => 0) hu hv hs R hr hQ hd ht hh hcut hwin hsize
  have he : flagged R = fun N M => if ∀ i ∈ R, 0 < N i then
      exp (-(↑((R.filter (fun i => N i = 1 ∧ M i = 1)).card) : ℝ)) else 0 := by
    funext N M
    exact (flag_pay R N M).trans (by congr 1)
  have he' : otherWeight (fun _ : α => (0:ℝ)) R =
      fun N => if ∀ i ∈ R, 0 < N i then (1:ℝ) else 0 := by
    funext N
    exact (coverage_pay R N).trans (by congr 1)
  unfold tiltedHit at hrw
  rw [← he, flags_zero hu hv] at hrw
  simpa only [loss, mul_zero, zero_div, he', sum_const_zero, allHit] using hrw

end PaperB.Penalty87
#print axioms PaperB.Penalty87.row_probability
#print axioms PaperB.Penalty87.row_coverage
