module
public import Square50

@[expose] public section

/-! A tilted sum of the loads of available colours. The tilt may
depend on the output state and may be any number in [0,1]. -/
noncomputable section
open scoped Classical
open Finset Real Flags PaperB Rare44 Redraw48
namespace Exponential50
set_option maxHeartbeats 1700000
variable {Ω C : Type*} [Fintype Ω] [Fintype C]

lemma exponential (p F Z : Ω → ℝ) (hn : ∀ s, 0 ≤ p s) (hp : ∑ s, p s = 1)
    (hz : ∑ s, p s * exp (Z s) ≤ exp 1) :
    ∑ s, p s * (F s ^ 2 * Z s) ≤ ent p (fun t => F t ^ 2) + tot p (fun t => F t ^ 2) := by
  let f t := F t ^ 2
  let b := tot p f
  have hb : 0 ≤ b := sum_nonneg fun s _ => mul_nonneg (hn s) (sq_nonneg _)
  rcases hb.eq_or_lt with he|hb
  · have h (s : Ω) : p s * f s = 0 := le_antisymm ((single_le_sum (s:=univ)
      (f:=fun s => p s * f s) (fun s _ => mul_nonneg (hn s) (sq_nonneg _))
      (mem_univ s)).trans_eq he.symm) (mul_nonneg (hn _) (sq_nonneg _))
    have he' : ent p f = 0 := Overlap.zero_mean hn (fun _ => sq_nonneg _) he.symm
    change ∑ s, p s * (f s * Z s) ≤ ent p f + b
    simp only [← mul_assoc,h,zero_mul,sum_const_zero,← he,he',zero_add,le_refl]
  have row s : f s * Z s ≤ Overlap.cost b (f s) + f s + b / exp 1 * exp (Z s) - b := by
    have ht := Overlap.cost_nn (mul_pos hb (exp_pos (Z s - 1))) (show 0 ≤ f s from sq_nonneg _)
    unfold Overlap.cost at *
    rw [log_mul hb.ne' (exp_pos _).ne', log_exp, exp_sub] at ht
    rw [div_eq_mul_inv] at ht
    rw [div_eq_mul_inv]
    linarith only [ht]
  have h := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (row s) (hn s)
  simp only [mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,mul_left_comm (p _) (b / exp 1),← mul_sum,← sum_mul,hp,one_mul] at h
  have he := Overlap.at_mean p f hp
  have h' := (mul_le_mul_of_nonneg_left hz (div_nonneg hb.le (exp_pos _).le)).trans_eq
    (div_mul_cancel₀ _ (exp_pos _).ne')
  change ∑ s, p s * (f s * Z s) ≤ ent p f + b
  change _ ≤ (∑ s, p s * Overlap.cost b (f s)) + b + _ - b at h
  change (∑ s, p s * Overlap.cost b (f s)) = ent p f at he
  linarith only [h,he,h']

omit [Fintype C] in
lemma expand (a : C → ℝ) (A : Finset C) :
    (∏ j ∈ A, (a j + 1)) = ∑ J ∈ A.powerset, ∏ j ∈ J, a j := by
  simpa only [prod_const_one,mul_one] using Finset.prod_add a (fun _ => (1:ℝ)) A

lemma point (a : C → ℝ) (A : Finset C) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    exp (p * ∑ j ∈ A, a j) ≤
      ∑ J ∈ (univ : Finset C).powerset, ind (J ⊆ A) * ∏ j ∈ J, exp (a j) := by
  rw [mul_sum, Real.exp_sum]
  calc
    _ ≤ ∏ j ∈ A, (exp (a j) + 1) := by
      refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun j _ => ?_)
      rcases le_total (a j) 0 with h|h
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp h)).trans
          (le_add_of_nonneg_left (exp_pos _).le)
      exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left h hp')).trans
        (le_add_of_nonneg_right zero_le_one)
    _ = _ := by
      rw [expand]
      have e : A.powerset = (univ : Finset C).powerset.filter (fun J => J ⊆ A) := by
        ext; simp
      rw [e, sum_filter]
      refine sum_congr rfl fun J _ => ?_
      by_cases he : J ⊆ A <;> simp [ind,he]

def fee (q : ℕ) := Real.log q + 4

theorem moment (hq : 0 < Fintype.card C) (p : Ω → ℝ) (hp : ∀ t, 0 ≤ p t)
    (A : Ω → Finset C) (a : C → ℝ) (tilt : Ω → ℝ)
    (htilt : ∀ t, 0 ≤ tilt t ∧ tilt t ≤ 1)
    (hj : ∀ J : Finset C, ∑ t, p t * ind (J ⊆ A t) ≤ exp (-(∑ j ∈ J, a j))) :
    ∑ t, p t * exp (tilt t * ∑ j ∈ A t, (a j - fee (Fintype.card C))) ≤ exp 1 := by
  let b := fee (Fintype.card C)
  let B := (univ : Finset C).powerset
  let w (J : Finset C) := ∏ j ∈ J, exp (a j - b)
  have h (J : Finset C) : ∑ t, p t * (ind (J ⊆ A t) * w J) ≤ ∏ _j ∈ J, exp (-b) := by
    simp only [← mul_assoc,← sum_mul]
    refine (mul_le_mul_of_nonneg_right (hj J) (show 0 ≤ w J by unfold w; positivity)).trans_eq ?_
    unfold w
    rw [← Real.exp_sum,← Real.exp_sum,← Real.exp_add]
    congr 1
    simp only [sum_sub_distrib,sum_neg_distrib]
    ring
  refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (point (fun j => a j - b) (A t) (htilt t).1 (htilt t).2) (hp t)).trans ?_
  change (∑ t, p t * ∑ J ∈ B, ind (J ⊆ A t) * w J) ≤ _
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun J _ => h J).trans ?_
  unfold B
  rw [← expand (fun _ => exp (-b))]
  refine (prod_le_prod₀ (fun _ _ => by positivity)
    (fun _ _ => Real.add_one_le_exp (exp (-b)))).trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp, sum_const, card_univ, nsmul_eq_mul,exp_neg,
    ← div_eq_mul_inv, div_le_one (exp_pos _)]
  have hq' : (0:ℝ) < Fintype.card C := by exact_mod_cast hq
  exact (Real.log_le_iff_le_exp hq').mp (by unfold b fee; linarith)

end Exponential50
#print axioms Exponential50.exponential
#print axioms Exponential50.moment
