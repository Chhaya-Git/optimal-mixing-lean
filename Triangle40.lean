module
public import Coupons38
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A finite inequality for the coverage ratio and the triangle factor.
Each draw may have its own distribution in the coverage inequality. -/
noncomputable section
open scoped Classical
open Finset Real
namespace PaperB.Coupon
variable {C : Type*} [Fintype C]

def cover (qs : List (Draw C)) (S : Finset C) : ℝ :=
  run (fun A ↦ if A = ∅ then 1 else 0) qs S

lemma cover_step (q : Draw C) (qs : List (Draw C)) (S : Finset C) :
    cover (q :: qs) S = ∑ j, q.p j * cover qs (S.erase j) := by
  simp only [cover, run]

lemma fewer (qs : List (Draw C)) {U S : Finset C} (h : U ⊆ S) :
    cover qs S ≤ cover qs U := by
  induction qs generalizing S U with
  | nil =>
    simp only [cover, run]
    split_ifs with hs hu hu
    · exact le_rfl
    · exact False.elim (hu (subset_empty.mp (hs ▸ h)))
    all_goals norm_num
  | cons q qs ih =>
    rw [cover_step, cover_step]
    exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (ih (erase_subset_erase j h)) (q.pos j)

lemma extra_draw (q : Draw C) (qs : List (Draw C)) (S : Finset C) :
    cover qs S ≤ cover (q :: qs) S := by
  rw [cover_step]
  convert sum_le_sum (s := univ) (fun i _ ↦
    mul_le_mul_of_nonneg_left (fewer qs (erase_subset i S)) (q.pos i)) using 1
  rw [← sum_mul, q.total, one_mul]

/-- The probability of hitting all targets, including i, is at most
the probability of hitting the others times the probability of hitting i. -/
theorem cover_one (qs : List (Draw C)) (S : Finset C) (i : C) (hi : i ∈ S) :
    cover qs S ≤ (1 - miss qs i) * cover qs (S.erase i) := by
  induction qs generalizing S with
  | nil =>
    have hn : S ≠ ∅ := ne_empty_of_mem hi
    simp [cover, run, hn, miss]
  | cons q qs ih =>
    have hm := (bounds qs i).1
    have h j : q.p j * cover qs (S.erase j) ≤
        (1 - miss qs i) * (q.p j * cover qs ((S.erase i).erase j)) +
        (if i = j then (q.p i * miss qs i) * cover qs (S.erase i) else 0) := by
      by_cases hij : i = j
      · subst j
        simp only [↓reduceIte, erase_idem]
        exact le_of_eq (by ring)
      simp only [hij, ↓reduceIte, add_zero]
      rw [erase_right_comm, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih _ (mem_erase.mpr ⟨hij,hi⟩)) (q.pos j)
    have hu := sum_le_sum (s := univ) (fun j _ ↦ h j)
    rw [sum_add_distrib, ← mul_sum, ← cover_step, ← cover_step,
      sum_ite_eq, ite_eq_left (mem_univ i)] at hu
    have hp := mul_le_mul_of_nonneg_left (extra_draw q qs (S.erase i))
      (mul_nonneg (q.pos i) hm)
    change _ ≤ (1 - (1 - q.p i) * miss qs i) * _
    linarith only [hu,hp]

/-- The relative gain in coverage from one extra draw is at least
the common probability of missing a given label before that draw. -/
theorem coverage_ratio (q : Draw C) (qs : List (Draw C)) {m : ℝ}
    (h : ∀ i, miss qs i = m) (hp : 0 < cover (q :: qs) univ) :
    m ≤ 1 - cover qs univ / cover (q :: qs) univ := by
  have he := sum_le_sum (s := univ) (fun i _ ↦
    mul_le_mul_of_nonneg_left (cover_one qs univ i (mem_univ i)) (q.pos i))
  simp_rw [h, mul_left_comm (q.p _) (1 - m)] at he
  rw [← sum_mul, q.total, one_mul, ← mul_sum, ← cover_step] at he
  exact le_sub_comm.mp ((div_le_iff₀ hp).mpr he)

end PaperB.Coupon

namespace PaperB.Isolation

/-- Sufficient condition for the triangle correction to be strictly
positive. Q is q−1 and m is the relative gain from an extra draw. -/
theorem triangle_pos {Q m : ℝ} (hq : 1 < Q) (hm : 1 / Q ≤ m) :
    0 < (1 - 1 / Q^2) * (1 + m / (Q - 1))^3 - 1 := by
  have hq' : 0 < Q := by linarith
  have h := sub_pos.mpr hq
  have hc : 0 < 1 - 1 / Q^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have h0 : 0 < m / (Q-1) := div_pos ((by positivity : 0 < 1/Q).trans_le hm) h
  have h1 : 1 < (1 - 1 / Q^2) * (1 + m / (Q - 1)) := by
    have hp := (div_le_iff₀ hq').mp hm
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hp hq'.le, mul_le_mul_of_nonneg_left hp h.le]
  have hh : 1 + m/(Q-1) ≤ (1 + m/(Q-1))^3 := by
    have hh' : 1 ≤ 1 + m/(Q-1) := by linarith
    exact le_self_pow₀ hh' (by decide)
  exact sub_pos.mpr (h1.trans_le (mul_le_mul_of_nonneg_left hh hc.le))

open Coupon in
theorem triangle_of_draws {C : Type*} [Fintype C] (q : Draw C) (qs : List (Draw C))
    {m Q : ℝ} (h : ∀ i, miss qs i = m) (hp : 0 < cover (q :: qs) univ)
    (hq : 1 < Q) (hm : 1 / Q ≤ m) :
    0 < (1 - 1 / Q^2) *
      (1 + (1 - cover qs univ / cover (q :: qs) univ) / (Q - 1))^3 - 1 :=
  triangle_pos hq (hm.trans (coverage_ratio q qs h hp))
end PaperB.Isolation
