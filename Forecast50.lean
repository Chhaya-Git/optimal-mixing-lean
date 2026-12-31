module
public import Copy50

@[expose] public section

/-! Control the observed count by a two-level conditional prediction.
We restrict to endpoints with small prediction before transferring the
test. Stability of the prediction then gives a uniform bound, even at
the exceptional starting states. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Fibre44 Redraw48 Copy50
open Draw44 (expect)
namespace Forecast50
set_option maxHeartbeats 1700000
variable {Ω B I : Type*} [Fintype Ω] [Fintype I]

def pair (A D : Ω → B) (Y : Ω → Prop) :=
  expect (redraw D) (expect (redraw A) (fun t => ind (Y t)))

def prediction (A D : I → Ω → B) (Y : I → Ω → Prop) (s : Ω) :=
  ∑ i, pair (A i) (D i) (Y i) s

def high (A D : I → Ω → B) (Y : I → Ω → Prop) (p : ℝ) (s : Ω) :=
  p < prediction A D Y s

def Stable (A D : I → Ω → B) (Y : I → Ω → Prop) (e : ℝ) : Prop :=
  ∀ i s r t, 0 < (redraw (D i)).P s r → 0 < (redraw (A i)).P r t →
    prediction A D Y s ≤ prediction A D Y t + e

lemma two (A D : Ω → B) (Y : Ω → Prop) (F : Ω → ℝ) :
    part F Y ≤ 4 * (∑ s, F s ^ 2 * pair A D Y s) +
      2 * condVar (redraw A) F + 4 * condVar (redraw D) F := by
  have h := transfer A F (indicator Y)
  have t := transfer D F (unit (redraw A) (indicator Y))
  unfold part pair
  linarith only [h,t]

variable (A D : I → Ω → B) (Y : I → Ω → Prop) {e p : ℝ}

lemma small (h : Stable A D Y e) (hp : 0 ≤ p+e) (s : Ω) :
    prediction A D (fun i t => Y i t ∧ ¬high A D Y p t) s ≤ p+e := by
  by_cases hs : prediction A D Y s ≤ p+e
  · refine le_trans (sum_le_sum fun i _ => Copy50.mono (redraw (D i))
      (Copy50.mono (redraw (A i)) ?_) s) hs
    intro t
    by_cases ht : Y i t ∧ ¬high A D Y p t
    · rw [ind_pos ht,ind_pos ht.1]
    rw [ind_neg ht]
    exact ind_nonneg _
  refine le_trans (le_of_eq (sum_eq_zero fun i _ => ?_)) hp
  refine sum_eq_zero fun r _ => ?_
  rcases ((redraw (D i)).nonneg s r).eq_or_lt with hr|hr
  · rw [← hr,zero_mul]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun t _ => ?_)
  rcases ((redraw (A i)).nonneg r t).eq_or_lt with ht|ht
  · rw [← ht,zero_mul]
  have ht' : high A D Y p t := lt_of_not_ge fun hn => hs ((h _ _ _ _ hr ht).trans
    (add_le_add hn le_rfl))
  exact mul_eq_zero_of_right _ (ind_neg (show ¬(Y i t ∧ ¬high A D Y p t) from fun hc => hc.2 ht'))

theorem test (h : Stable A D Y e) (hp : 0 ≤ p+e) (F : Ω → ℝ) (J : Ω → Prop)
    {a : ℝ} (ha : 0 ≤ a) (hj : ∀ s, J s → a ≤ ∑ i, ind (Y i s)) :
    a * (part F J - part F (high A D Y p)) ≤ 4 * (p+e) * normSq F +
      2 * (∑ i, condVar (redraw (A i)) F) + 4 * (∑ i, condVar (redraw (D i)) F) := by
  let Z i t := Y i t ∧ ¬high A D Y p t
  have lower : a * (part F J - part F (high A D Y p)) ≤ ∑ i, part F (Z i) := by
    rw [part,part,← sum_sub_distrib,mul_sum]
    unfold part
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i t => F t^2 * ind (Z i t))]
    refine sum_le_sum fun t _ => ?_
    by_cases he : high A D Y p t
    · rw [ind_pos he,mul_one]
      exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr
        (mul_le_of_le_one_right (sq_nonneg _) (indicator J t).2))).trans
        (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (ind_nonneg _))
    rw [ind_neg he,mul_zero,sub_zero]
    simp only [Z,he,not_false_eq_true,and_true,← mul_sum]
    by_cases ht : J t
    · rw [ind_pos ht,mul_one,mul_comm]
      exact mul_le_mul_of_nonneg_left (hj t ht) (sq_nonneg _)
    rw [ind_neg ht,mul_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => ind_nonneg _)
  have upper : (∑ i, ∑ s, F s ^ 2 * pair (A i) (D i) (Z i) s) ≤ (p+e) * normSq F := by
    rw [sum_comm,normSq,mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum,mul_comm (p+e)]
    exact mul_le_mul_of_nonneg_left (small A D Y h hp s) (sq_nonneg _)
  have hh := sum_le_sum (s:=univ) fun i _ => two (A i) (D i) (Z i) F
  simp only [sum_add_distrib, ← mul_sum] at hh
  linarith only [lower,upper,hh]

end Forecast50
#print axioms Forecast50.small
#print axioms Forecast50.test
