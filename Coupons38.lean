module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Independent draws with arbitrary, possibly different distributions.
A label is missing if none of the draws selects it. The generating function
estimate needs no independence assumption on the missing indicators. -/
noncomputable section
open scoped Classical
open Finset Real
namespace PaperB.Coupon

variable {C : Type*} [Fintype C]

structure Draw (C : Type*) [Fintype C] where
  p : C → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

lemma Draw.le (q : Draw C) (i : C) : q.p i ≤ 1 :=
  (single_le_sum (f := q.p) (fun j _ => q.pos j) (mem_univ i)).trans_eq q.total

/-- Expected value of a function of the set left after all draws. -/
def run (f : Finset C → ℝ) : List (Draw C) → Finset C → ℝ
  | [], S => f S
  | q :: qs, S => ∑ i, q.p i * run f qs (S.erase i)

def miss (qs : List (Draw C)) (i : C) := (qs.map (fun q => 1 - q.p i)).prod

lemma bounds (qs : List (Draw C)) (i : C) :
    0 ≤ miss qs i ∧ miss qs i ≤ 1 := by
  induction qs with
  | nil => simp [miss]
  | cons q qs ih =>
    change 0 ≤ (1-q.p i) * miss qs i ∧ (1-q.p i) * miss qs i ≤ 1
    exact ⟨mul_nonneg (sub_nonneg.mpr (q.le i)) ih.1,
      (mul_le_of_le_one_left ih.1 (by linarith [q.pos i])).trans ih.2⟩

lemma one_step (q : Draw C) (a b : C → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, a i + b i = 1) (S : Finset C) :
    (∑ i, q.p i * ∏ j ∈ S.erase i, a j) ≤ ∏ j ∈ S, (a j + q.p j * b j) := by
  have hi (i : C) : (∏ j ∈ S.erase i, a j) = (∏ j ∈ S, a j) +
      (if i ∈ S then b i * ∏ j ∈ S.erase i, a j else 0) := by
    by_cases h : i ∈ S
    · rw [ite_eq_left h, ← mul_prod_erase _ a h, ← add_mul, hab, one_mul]
    · simp [h]
  conv_lhs =>
    arg 2
    ext i
    rw [hi, mul_add, mul_ite, mul_zero, ← mul_assoc]
  rw [sum_add_distrib, ← sum_mul, q.total, one_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  clear hi
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, erase_insert hi]
    have hid (j) (hj : j ∈ S) :
        q.p j * b j * (∏ k ∈ (insert i S).erase j, a k) =
        a i * (q.p j * b j * ∏ k ∈ S.erase j, a k) := by
      rw [erase_insert_of_ne (show i ≠ j by rintro rfl; contradiction),
        prod_insert (by simp [hi])]
      ring
    rw [sum_congr rfl hid, ← Finset.mul_sum]
    have hprod : (∏ j ∈ S, a j) ≤ ∏ j ∈ S, (a j + q.p j * b j) := by
      exact prod_le_prod₀ (fun j _ => ha j)
        (fun j _ => le_add_of_nonneg_right (mul_nonneg (q.pos _) (hb _)))
    linarith only [mul_le_mul_of_nonneg_left ih (ha i),
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (q.pos i) (hb i))]

lemma runs_mono {f g : Finset C → ℝ} (h : ∀ S, f S ≤ g S)
    (qs : List (Draw C)) (S : Finset C) : run f qs S ≤ run g qs S := by
  induction qs generalizing S with
  | nil => exact h S
  | cons q qs ih =>
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (q.pos i)

lemma runs_scale (f : Finset C → ℝ) (t : ℝ) (qs : List (Draw C)) (S : Finset C) :
    run (fun A => t * f A) qs S = t * run f qs S := by
  induction qs generalizing S with
  | nil => rfl
  | cons q qs ih =>
    simp only [run, ih, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The product bound is proved by induction on the draws. -/
lemma product_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (qs : List (Draw C)) (S : Finset C) :
    run (fun A => (1-t)^A.card) qs S ≤ ∏ i ∈ S, (1 - t * miss qs i) := by
  induction qs generalizing S with
  | nil => simp [run, miss]
  | cons q qs ih =>
    let b := fun i => t * miss qs i
    let a := fun i => 1 - b i
    have ha (i : C) : 0 ≤ a i := sub_nonneg.mpr
      ((mul_le_of_le_one_left (bounds qs i).1 ht').trans (bounds qs i).2)
    have hb (i : C) : 0 ≤ b i := mul_nonneg ht (bounds qs i).1
    rw [run]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (q.pos i)).trans ?_
    refine (one_step q a b ha hb (fun i => sub_add_cancel _ _) S).trans_eq ?_
    apply prod_congr rfl
    intro i _
    change 1 - t * miss qs i + q.p i * (t * miss qs i) = 1 - t * ((1-q.p i) * miss qs i)
    ring

def small (r : ℝ) (A : Finset C) : ℝ := if (A.card : ℝ) ≤ r then 1 else 0

theorem lower_tail (qs : List (Draw C)) (S : Finset C) (r : ℝ) {rate : ℝ} (hrate : 0 ≤ rate) :
    run (small r) qs S ≤ exp (rate * r - (1 - exp (-rate)) * ∑ i ∈ S, miss qs i) := by
  let t := 1 - exp (-rate)
  have ht : 0 ≤ t := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hrate))
  have ht' : t ≤ 1 := sub_le_self _ (exp_pos _).le
  have h (A : Finset C) : small r A ≤ exp (rate * r) * (1-t)^A.card := by
    rw [show 1-t = exp (-rate) by unfold t; ring, ← exp_nat_mul, ← exp_add]
    unfold small
    split
    · rename_i hA
      exact one_le_exp_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_left hA hrate])
    · exact (exp_pos _).le
  refine (runs_mono h qs S).trans ?_
  rw [runs_scale, sub_eq_add_neg (rate*r), exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine (product_bound ht ht' qs S).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  apply prod_le_prod₀
  · exact fun i _ => sub_nonneg.mpr
      ((mul_le_of_le_one_left (bounds qs i).1 ht').trans (bounds qs i).2)
  · intro i _
    rw [sub_eq_add_neg, add_comm]
    exact add_one_le_exp _

theorem window (qs : List (Draw C)) (S : Finset C) {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hm : 49/100 * ℓ ≤ ∑ i ∈ S, miss qs i) :
    run (small (30/100 * ℓ)) qs S ≤ exp (-ℓ/30) := by
  have hex : exp (-(1/2)) ≤ 62/100 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16+1) (add_one_le_exp _) 8
    rw [← exp_nat_mul, show (↑(8:ℕ) : ℝ)*(1/16) = 1/2 by norm_num] at h
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  refine (lower_tail qs S _ (by norm_num : (0:ℝ) ≤ 1/2)).trans (exp_le_exp.mpr ?_)
  have hs : (38/100) * (49/100 * ℓ) ≤ (1 - exp (-(1/2))) * ∑ i ∈ S, miss qs i :=
    mul_le_mul (by linarith) hm (by positivity) (by linarith)
  linarith

/-- Sum of the individual missing probabilities is the mean list length. -/
theorem mean (qs : List (Draw C)) (S : Finset C) :
    run (fun A => (A.card : ℝ)) qs S = ∑ i ∈ S, miss qs i := by
  induction qs generalizing S with
  | nil => simp [run, miss]
  | cons q qs ih =>
    have h (i : C) : (∑ j ∈ S.erase i, miss qs j) =
        ∑ j ∈ S, (if i = j then 0 else miss qs j) := by
      by_cases hi : i ∈ S
      · rw [← add_sum_erase S (fun j => if i = j then (0:ℝ) else miss qs j) hi,
          ite_eq_left rfl, zero_add]
        exact sum_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1.symm).symm
      · rw [erase_eq_of_notMem hi]
        apply sum_congr rfl
        intro j hj
        rw [ite_eq_right (by rintro rfl; contradiction : i ≠ j)]
    simp only [run, ih, h, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    change _ = (1-q.p j) * miss qs j
    rw [← add_sum_erase univ _ (mem_univ j), ite_eq_left rfl, mul_zero, zero_add]
    have hs : (∑ i ∈ univ.erase j, q.p i) = 1 - q.p j := by
      rw [← q.total, ← add_sum_erase univ _ (mem_univ j)]
      ring
    rw [← hs, Finset.sum_mul]
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]

/-- Exponential tangent-line form of the final Jensen step.
Each b_i upper-bounds the total negative log avoidance of label i.
The bound can be given directly as a lower bound on its miss probability. -/
lemma jensen (qs : List (Draw C)) (S : Finset C) (b : C → ℝ) (a : ℝ)
    (hb : ∀ i ∈ S, exp (-b i) ≤ miss qs i)
    (hs : (∑ i ∈ S, b i) ≤ S.card * a) :
    (S.card : ℝ) * exp (-a) ≤ ∑ i ∈ S, miss qs i := by
  calc
    _ ≤ exp (-a) * ∑ i ∈ S, (a - b i + 1) := by
      rw [mul_comm _ (exp _)]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [sum_const, nsmul_eq_mul, mul_one]; linarith
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i hi => le_trans ?_ (hb i hi)
      refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
      rw [← exp_add]; congr 1; ring

theorem window_of_cost (qs : List (Draw C)) (S : Finset C) (b : C → ℝ) (a : ℝ)
    {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hb : ∀ i ∈ S, exp (-b i) ≤ miss qs i)
    (hs : (∑ i ∈ S, b i) ≤ S.card * a)
    (hsize : 49/100 * ℓ ≤ S.card * exp (-a)) :
    run (small (30/100 * ℓ)) qs S ≤ exp (-ℓ/30) :=
  window qs S hl (hsize.trans (jensen qs S b a hb hs))

def cost (q : Draw C) (i : C) := q.p i + 2 * q.p i ^ 2
def budget (qs : List (Draw C)) (i : C) := (qs.map (fun q => cost q i)).sum
def collision (qs : List (Draw C)) := (qs.map (fun q => ∑ i, q.p i ^ 2)).sum

lemma avoid {x : ℝ} (hx : x ≤ 1/2) :
    exp (-(x + 2*x^2)) ≤ 1 - x := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x + 2*x^2)) (by linarith : 0 ≤ 1 - x)
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 - 2*x)]

lemma budget_miss (qs : List (Draw C)) (i : C) (hi : ∀ q ∈ qs, q.p i ≤ 1/2) :
    exp (-budget qs i) ≤ miss qs i := by
  induction qs with
  | nil => simp [budget, miss]
  | cons q qs ih =>
    change exp (-(cost q i + budget qs i)) ≤ (1-q.p i) * miss qs i
    rw [neg_add, exp_add]
    exact mul_le_mul (avoid (hi q (by simp))) (ih (fun p hp => hi p (by simp [hp])))
      (exp_pos _).le (sub_nonneg.mpr (q.le i))

lemma total_cost (qs : List (Draw C)) :
    (∑ i, budget qs i) = qs.length + 2 * collision qs := by
  induction qs with
  | nil => simp [budget, collision]
  | cons q qs ih =>
    have h (i) : budget (q :: qs) i = q.p i + 2*q.p i^2 + budget qs i := rfl
    rw [show collision (q :: qs) = (∑ i, q.p i ^ 2) + collision qs by rfl]
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, q.total, ih, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The good children have small atoms. Bad outputs have already been
excluded from S and the bound holds for every such surviving set. -/
theorem window_of_rows (qs : List (Draw C)) (S : Finset C) (a : ℝ)
    {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hatom : ∀ q ∈ qs, ∀ i ∈ S, q.p i ≤ 1/2)
    (hc : (qs.length : ℝ) + 2 * collision qs ≤ S.card * a)
    (hsize : 49/100 * ℓ ≤ S.card * exp (-a)) :
    run (small (30/100 * ℓ)) qs S ≤ exp (-ℓ/30) := by
  refine window_of_cost qs S (budget qs) a hl
    (fun i hi => budget_miss qs i (fun q hq => hatom q hq i hi)) ?_ hsize
  rw [← total_cost] at hc
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_) hc
  intro i _ _
  unfold budget
  apply List.sum_nonneg
  intro z hz
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
  exact add_nonneg (q.pos i) (by positivity)

#print axioms mean
#print axioms lower_tail
#print axioms window_of_rows
end PaperB.Coupon
