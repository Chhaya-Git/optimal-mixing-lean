module
public import Marked87
public import FlagPay87
public import Collapsed87
public import Cover87

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Finset Real
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Probability of seeing all required names R at least once. -/
def allHit (p : α → ℝ) (d : ℕ) (R : Finset α) :=
  expect p d (fun N => if ∀ i ∈ R, 0 < N i then (1:ℝ) else 0) 0

/-- The indicator of coverage times exp(-U), averaged over d independent
draws, with U the number of required names seen once and marked flexible. -/
def tiltedHit (p u : α → ℝ) (d : ℕ) (R : Finset α) :=
  marked p u d (fun N M => if ∀ i ∈ R, 0 < N i then
    exp (-(↑((R.filter (fun i => N i = 1 ∧ M i = 1)).card) : ℝ)) else 0) 0 0

/-- Paper B (6.2), allowing names outside the required set, zero masses,
deterministic letters and zero coverage. -/
theorem sole_blocker (p u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ p i)
    (hs : ∑ i, p i = 1) (R : Finset α) (d : ℕ) :
    tiltedHit p u d R ≤ allHit p d R *
      exp (-(1-exp (-1)) * ∑ i ∈ R, (d:ℝ)*u i*(1-p i)^(d-1)) := by
  have h := collapsed_bound p u hu hv hs R d
  rw [← flags_zero hu hv] at h
  have he : flagged R = fun N M => if ∀ i ∈ R, 0 < N i then
      exp (-(↑((R.filter (fun i => N i = 1 ∧ M i = 1)).card) : ℝ)) else 0 := by
    funext N M
    have h' := flag_pay R N M
    exact h'.trans (by congr 1)
  have he' : otherWeight (fun _ : α => (0:ℝ)) R =
      fun N => if ∀ i ∈ R, 0 < N i then (1:ℝ) else 0 := by
    funext N
    exact (coverage_pay R N).trans (by congr 1)
  rw [he, he'] at h
  exact h

theorem subset_hit (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (d : ℕ)
    (R K : Finset α) (hK : K ⊆ R) :
    allHit p d R ≤ allHit p d K := by
  suffices h : ∀ N : α → ℕ, expect p d (fun c => if ∀ i ∈ R, 0 < c i then (1:ℝ) else 0) N ≤
      expect p d (fun c => if ∀ i ∈ K, 0 < c i then (1:ℝ) else 0) N from h 0
  induction d with
  | zero =>
    intro N
    simp only [expect]
    split
    · rename_i hr
      rw [ite_eq_left (fun i hi => hr i (hK hi))]
    · split <;> norm_num
  | succ d ih =>
    intro N
    rw [expect, expect]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (hp i)

/-- Keep the penalty on every original name even when dropping some
coverage requirements. This is the order of operations in §7. -/
theorem drop_after_penalty (p u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ p i)
    (hs : ∑ i, p i = 1) (R K : Finset α) (hK : K ⊆ R) (d : ℕ) :
    tiltedHit p u d R ≤
      PaperB.Draw84.mixed (∑ i ∈ K, p i) (List.replicate d (fun i : ↥K => p i.val)) univ *
      exp (-(1-exp (-1)) * ∑ i ∈ R, (d:ℝ)*u i*(1-p i)^(d-1)) := by
  rw [← coverage_mixed p hs K d]
  exact (sole_blocker p u hu hv hs R d).trans (mul_le_mul_of_nonneg_right
    (subset_hit p (fun i => (hu i).trans (hv i)) d R K hK) (exp_pos _).le)

end PaperB.Penalty87
#print axioms PaperB.Penalty87.sole_blocker
#print axioms PaperB.Penalty87.drop_after_penalty
