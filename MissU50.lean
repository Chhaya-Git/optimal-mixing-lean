module
public import ObserveU50

@[expose] public section

/-! Two different labels have negatively correlated indicators for
surviving independent coupon draws. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 Coupon
namespace MissU50
set_option maxHeartbeats 1700000
variable {C : Type*} [Fintype C]

def survival (i : C) (qs : List (Draw C)) (S : Finset C) :=
  if i ∈ S then miss qs i else 0

lemma nn (i : C) (qs : List (Draw C)) (S : Finset C) : 0 ≤ survival i qs S := by
  unfold survival
  split_ifs
  · exact (bounds _ _).1
  exact le_rfl

lemma cons (i : C) (q : Draw C) (qs : List (Draw C)) (S : Finset C) :
    survival i (q::qs) S = (1-q.p i) * survival i qs S := by
  simp only [survival,miss,List.map_cons,List.prod_cons,mul_ite,mul_zero]

lemma erased (i k : C) (qs : List (Draw C)) (S : Finset C) :
    survival i qs (S.erase k) = if i = k then 0 else survival i qs S := by
  by_cases he : i = k <;> simp [survival,he,mem_erase]

theorem joint {i j : C} (he : i ≠ j) (qs : List (Draw C)) (S : Finset C) :
    run (fun T => ind (i ∈ T) * ind (j ∈ T)) qs S ≤ survival i qs S * survival j qs S := by
  induction qs generalizing S with
  | nil =>
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [run,survival,miss,ind,hi,hj]
  | cons q qs ih =>
    rw [run]
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih (S.erase k)) (q.pos k)).trans ?_
    let t := survival i qs S * survival j qs S
    have h0 : 0 ≤ t := mul_nonneg (nn _ _ _) (nn _ _ _)
    have e k : q.p k * (survival i qs (S.erase k) * survival j qs (S.erase k)) =
        q.p k*t - (if i = k then q.p k*t else 0) - (if j = k then q.p k*t else 0) := by
      by_cases hi : i = k
      · subst k; simp [erased, Ne.symm he]
      by_cases hj : j = k
      · subst k; simp [erased,he]
      simp [erased,hi,hj,t]
    rw [sum_congr rfl (fun k _ => e k),sum_sub_distrib,sum_sub_distrib,← sum_mul,q.total,
      sum_ite_eq,sum_ite_eq,ite_eq_left (mem_univ i),ite_eq_left (mem_univ j),cons,cons]
    have h := mul_nonneg (mul_nonneg (q.pos i) (q.pos j)) h0
    unfold t at *
    linarith only [h]

end MissU50
#print axioms MissU50.joint
