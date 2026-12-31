module
public import Mixing50

@[expose] public section

/-! Given sufficiently many long lists around a child, Jensen's
inequality and the coupon lower tail bound its output atoms. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Coupon Frame45
namespace AtomBudget50
set_option maxHeartbeats 2000000
variable {ℓ R q r b : ℝ}

def cap (R : ℝ) := 32 * exp (4*R)
def level (R ℓ : ℝ) := ℓ / (16*exp (4*R))

lemma cap_pos (R : ℝ) : 0 < cap R := by unfold cap; positivity
lemma level_pos (hl : 0 < ℓ) (R : ℝ) : 0 < level R ℓ := by unfold level; positivity

lemma ratio (hl : 10^36 ≤ ℓ) (hc : 2 * cap R ≤ ℓ) :
    R / ℓ ≤ 1 / 2 := by
  unfold cap at hc
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith [Real.add_one_le_exp (4*R)]

lemma room (hl : 10^36 ≤ ℓ) (hd : exp ℓ ≤ q*ℓ)
    (hs : q ≤ b + ℓ^2 + 1 + exp ℓ / ℓ^3) :
    (q-b)*ℓ ≤ q/1000 := by
  have h1 : 1 ≤ ℓ := by linarith
  have hp : 0 < ℓ := by linarith
  have hq : 0 < q := pos_of_mul_pos_left ((exp_pos _).trans_le hd) hp.le
  have h2 := Price50.reserves hl (Allowance50.wide hl) hd
  have h3 : exp ℓ / ℓ^3 * ℓ ≤ q/10000 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hd hp.le,
      mul_le_mul_of_nonneg_left (show 10000 ≤ ℓ by linarith)
        (by positivity : 0 ≤ q*ℓ^2)]
  linarith only [h2,h3,hp,hq,mul_le_mul_of_nonneg_right hs hp.le]

lemma size (hl : 1 ≤ ℓ) (hR : 1 ≤ R) (hq : 0 < q) (hr : 0 < r) (hr' : r ≤ ℓ)
    (he : ℓ/2 ≤ q * exp (-r)) (hh : (q-b)*ℓ ≤ q/1000) :
    q*r + 2 * (q*R) ≤ b * (r+4*R) ∧
    4 * level R ℓ ≤ b * exp (-(r+4*R)) := by
  have hh' : (q-b)*r ≤ q/1000 ∧ q-b ≤ q/1000 := by
    rcases le_total 0 (q-b) with h|h
    · exact ⟨(mul_le_mul_of_nonneg_left hr' h).trans hh,
        (le_mul_of_one_le_right h hl).trans hh⟩
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg h hr.le).trans (by positivity),
      h.trans (by positivity)⟩
  refine ⟨?_,?_⟩
  · linarith only [hh'.1,mul_le_mul_of_nonneg_right hh'.2 (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_left hR hq.le,hq]
  have h1 : q/2 ≤ b := by linarith [hh'.2]
  rw [level,neg_add,exp_add,← mul_assoc,exp_neg (4*R)]
  have h2 : ℓ/4 ≤ b * exp (-r) := by
    linarith only [he,mul_le_mul_of_nonneg_right h1 (exp_pos (-r)).le]
  exact (show 4*(ℓ/(16*exp (4*R))) = ℓ/4 * (exp (4*R))⁻¹ by ring).trans_le
    (mul_le_mul_of_nonneg_right h2 (by positivity))

lemma tail {C : Type*} [Fintype C] (qs : List (Draw C)) (S : Finset C)
    (a t : ℝ) (hp : 0 < t) (hatom : ∀ q ∈ qs, ∀ i, q.p i ≤ 1/2)
    (hc : (qs.length : ℝ) + 2 * collision qs ≤ S.card * a)
    (he : 4*t ≤ S.card * exp (-a)) :
    run (small t) qs S ≤ 1/t := by
  have h1 : 4*t ≤ ∑ i ∈ S, miss qs i := by
    refine he.trans (jensen qs S (budget qs) a
      (fun i _ => budget_miss qs i (fun q hq => hatom q hq i)) ?_)
    rw [← total_cost] at hc
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans hc
    intro i _ _
    unfold budget
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact add_nonneg (q.pos i) (by positivity)
  have h2 : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  refine (lower_tail qs S t (by norm_num : (0:ℝ) ≤ 1)).trans
    (le_trans (b:=exp (-t)) (exp_le_exp.mpr ?_) ?_)
  · linarith only [h1,mul_le_mul_of_nonneg_right h2
      (show 0 ≤ ∑ i ∈ S, miss qs i by linarith)]
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp t])

end AtomBudget50
#print axioms AtomBudget50.size
#print axioms AtomBudget50.tail
