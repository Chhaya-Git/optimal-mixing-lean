module
public import Redraw48

@[expose] public section

/-! Transfer of the squared weight through each local redraw. Only the
initial square is multiplied by the sensitivity factor K. -/
noncomputable section
open scoped Classical
open Finset Real Rare44
namespace Redraw48
variable {Ω : Type*} [Fintype Ω]

def tag (J E : Ω → Prop) (m : Ω → ℝ) (t : Ω) := ind (J t) * m t * ind (E t)
def change (X : Experiment Ω) (Q F : Ω → ℝ) :=
  ∑ s, ∑ t, X.P s t * Q t * |F t ^ 2 - F s ^ 2|

/-- An endpoint estimate. The correction retains the full terminal weight. -/
theorem transfer (F : Ω → ℝ) (J E : Ω → Prop) (X : Experiment Ω)
    (m : Ω → ℝ) (hm : ∀ s, 0 ≤ m s)
    {p K : ℝ} (hp : ∀ s, X.hit E s ≤ p) (hK : 0 ≤ K)
    (hc : ∀ s t, 0 < X.P s t → J t → m t ≤ K * m s) :
    ∑ t, F t ^ 2 * tag J E m t ≤
      K * p * (∑ s, F s ^ 2 * m s) + change X (tag J E m) F := by
  rw [X.sum_eq, change, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have pre : ∑ t, X.P s t * (F s ^ 2 * tag J E m t) ≤ K * p * (F s ^ 2 * m s) := by
    calc ∑ t, X.P s t * (F s ^ 2 * tag J E m t)
        ≤ ∑ t, (K * (F s ^ 2 * m s)) * (X.P s t * ind (E t)) := by
          refine sum_le_sum fun t _ => ?_
          rcases (X.nonneg s t).eq_or_lt with h0|h
          · rw [← h0, zero_mul, zero_mul, mul_zero]
          have hq : tag J E m t ≤ K * m s * ind (E t) := by
            refine mul_le_mul_of_nonneg_right ?_ (ind_nonneg _)
            by_cases hJ : J t
            · rw [ind_pos hJ, one_mul]
              exact hc s t h hJ
            · rw [ind_neg hJ, zero_mul]; exact mul_nonneg hK (hm _)
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq
            (sq_nonneg _)) h.le).trans_eq (by ring)
      _ ≤ _ := by
          rw [← mul_sum]
          exact (mul_le_mul_of_nonneg_left (hp s)
            (mul_nonneg hK (mul_nonneg (sq_nonneg _) (hm _)))).trans_eq (by ring)
  refine le_trans ?_ (add_le_add_left pre _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have htag : 0 ≤ tag J E m t := mul_nonneg (mul_nonneg (ind_nonneg _) (hm _)) (ind_nonneg _)
  have h := mul_le_mul_of_nonneg_left (le_abs_self (F t ^ 2 - F s ^ 2))
    (mul_nonneg (X.nonneg s t) htag)
  linarith

/-- If a deterministic envelope W is available, discard the state-dependent
weight before applying the conditional entropy estimate. -/
theorem near (F : Ω → ℝ) (J E : Ω → Prop) (X : Experiment Ω)
    (m : Ω → ℝ) {a W : ℝ} (ha : 0 < a) (hp : ∀ s, X.hit E s ≤ exp (-(2*a)))
    (hW : 0 ≤ W) (henv : ∀ s, J s → m s ≤ W) :
    ∑ t, F t ^ 2 * tag J E m t ≤
      W * (exp (-a) / a * normSq F + condEnt X F / a) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (entropy_bound F X E ha hp) hW)
  rw [part, mul_sum]
  refine sum_le_sum fun t _ => ?_
  have ht : ind (J t) * m t ≤ W := by
    by_cases h : J t
    · rw [ind_pos h, one_mul]; exact henv _ h
    · rw [ind_neg h, zero_mul]; exact hW
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (ind_nonneg _))
    (sq_nonneg _)).trans_eq (by ring)

variable {Z A : Type*} [Fintype Z] [Fintype A]

/-- Use an arbitrary deterministic selection of nearby centres, retaining
the correction on the remaining centres. The nonnegative first term is
summed for all centres using the row bound. -/
theorem centres (F : Ω → ℝ) (J : Ω → Prop) (l : Z → A → ℝ)
    (hl : ∀ z a, 0 ≤ l z a) (E : Z → A → Ω → Prop)
    (m : Z → Ω → ℝ) (hm : ∀ z s, 0 ≤ m z s) (hrow : ∀ s, ∑ z, m z s ≤ 1)
    (X : Z → A → Experiment Ω)
    {b K Λ : ℝ} (hb : 0 < b) (hp : ∀ z a s, (X z a).hit (E z a) s ≤ exp (-(2*b)))
    (hK : 0 ≤ K)
    (hc : ∀ z a s t, 0 < (X z a).P s t → J t → m z t ≤ K * m z s)
    (hΛ : 0 ≤ Λ) (hlim : ∀ z, ∑ a, l z a ≤ Λ)
    (hcover : ∀ s, J s → 1/2 ≤ ∑ z, ∑ a, l z a * m z s * ind (E z a s))
    (N : Finset Z) (W : Z → ℝ) (hW : ∀ z ∈ N, 0 ≤ W z)
    (henv : ∀ z ∈ N, ∀ s, J s → m z s ≤ W z) :
    part F J ≤ 2*K*exp (-(2*b))*Λ*normSq F +
      2 * ∑ z, ∑ a, l z a *
        (if z ∈ N then W z * (exp (-b) / b * normSq F + condEnt (X z a) F / b)
         else change (X z a) (tag J (E z a) (m z)) F) := by
  let r := K * exp (-(2*b))
  have hr : 0 ≤ r := mul_nonneg hK (exp_pos _).le
  let u z := ∑ s, F s ^ 2 * m z s
  have hu z : 0 ≤ u z := sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (hm z s)
  let B z a := if z ∈ N then W z * (exp (-b) / b * normSq F + condEnt (X z a) F / b)
    else change (X z a) (tag J (E z a) (m z)) F
  have one z a : ∑ t, F t ^ 2 * tag J (E z a) (m z) t ≤ r * u z + B z a := by
    unfold B
    split_ifs with hn
    · exact le_add_of_nonneg_of_le (mul_nonneg hr (hu z))
        (near F J _ _ _ hb (hp z a) (hW z hn) (henv z hn))
    · exact transfer F J _ _ _ (hm z) (hp z a) hK (hc z a)
  have hmass : (1/2) * part F J ≤
      ∑ z, ∑ a, l z a * ∑ s, F s ^ 2 * tag J (E z a) (m z) s := by
    calc (1/2) * part F J
        ≤ ∑ s, F s ^ 2 * ind (J s) * (∑ z, ∑ a, l z a * m z s * ind (E z a s)) := by
          rw [part, mul_sum]
          refine sum_le_sum fun s _ => ?_
          rw [mul_comm (1/2 : ℝ)]
          by_cases hj : J s
          · exact mul_le_mul_of_nonneg_left (hcover s hj) (mul_nonneg (sq_nonneg _) (ind_nonneg _))
          · simp [ind_neg hj]
      _ = _ := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun s _ => by unfold tag; ring
  have hcoef : ∑ z, ∑ a, l z a * (r * u z) ≤ Λ * r * normSq F := by
    simp_rw [← sum_mul]
    refine le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hlim z)
      (mul_nonneg hr (hu z))) ?_
    simp only [← mul_assoc, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hΛ hr)
    unfold u normSq
    rw [sum_comm]
    exact sum_le_sum fun s _ => by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (hrow _)
  have h := hmass.trans (sum_le_sum fun z _ => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (one z a) (hl z a))
  simp only [mul_add, sum_add_distrib] at h
  change part F J ≤ _ + 2 * ∑ z, ∑ a, l z a * B z a
  unfold r at *
  linarith only [h, hcoef]

end Redraw48
#print axioms Redraw48.transfer
#print axioms Redraw48.near
#print axioms Redraw48.centres
