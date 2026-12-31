module
public import Branch50

@[expose] public section

/-! An elementary sufficient condition on the output probabilities
of the children. Charge a large atom once for excluding its name,
and charge all squared probabilities when estimating the mean. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Coupon Rare44
namespace Burden50
set_option maxHeartbeats 2000000
variable {C : Type*} [Fintype C] {ℓ : ℝ}

def heavy (q : Draw C) := univ.filter (fun i => 1/2 < q.p i)

def price (ℓ : ℝ) (q : Draw C) :=
  (∑ i, q.p i ^ 2) + ℓ * (heavy q).card

lemma nonneg (h : 0 ≤ ℓ) (q : Draw C) : 0 ≤ price ℓ q := by
  unfold price
  positivity

lemma no_heavy (q : Draw C) (h : ∀ i, q.p i ≤ 1/2) :
    price ℓ q = ∑ i, q.p i ^ 2 := by
  have he : heavy q = ∅ := by
    exact eq_empty_of_forall_notMem fun i hi => not_lt.mpr (h i) (mem_filter.mp hi).2
  simp [price,he]

lemma upper (h : 1 ≤ ℓ) (q : Draw C) : price ℓ q ≤ 3*ℓ := by
  have h1 : (∑ i, q.p i ^ 2) ≤ 1 := by
    refine (sum_le_sum fun i _ => ?_).trans_eq q.total
    exact pow_le_of_le_one (q.pos i) (q.le i) (by decide : 2 ≠ 0)
  have h2 : ((heavy q).card : ℝ) ≤ 2 := by
    have hp : (∑ i ∈ heavy q, (1/2:ℝ)) ≤ 1 :=
      ((sum_le_sum fun i hi => le_of_lt (mem_filter.mp hi).2).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => q.pos i))).trans_eq q.total
    rw [sum_const,nsmul_eq_mul] at hp
    linarith only [hp]
  unfold price
  linarith only [h,h1,mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ ℓ)]

def charge (ℓ : ℝ) (qs : List (Draw C)) := (qs.map (price ℓ)).sum

def removed : List (Draw C) → Finset C
  | [] => ∅
  | q::qs => heavy q ∪ removed qs

lemma removed_atom (qs : List (Draw C)) (q : Draw C) (h : q ∈ qs) (i : C)
    (hi : i ∉ removed qs) : q.p i ≤ 1/2 := by
  induction qs with
  | nil => contradiction
  | cons p qs ih =>
    rw [removed,mem_union] at hi
    rcases List.mem_cons.mp h with rfl|hh
    · exact le_of_not_gt fun he => hi (Or.inl (mem_filter.mpr ⟨mem_univ _,he⟩))
    exact ih hh (fun he => hi (Or.inr he))

lemma split (h : 0 ≤ ℓ) (qs : List (Draw C)) :
    collision qs + ℓ * (removed qs).card ≤ charge ℓ qs := by
  induction qs with
  | nil => simp [charge,collision,removed]
  | cons q qs ih =>
    change (∑ i, q.p i ^ 2) + collision qs + ℓ * (heavy q ∪ removed qs).card ≤
      price ℓ q + charge ℓ qs
    have hc : ((heavy q ∪ removed qs).card : ℝ) ≤
        (heavy q).card + ((removed qs).card:ℝ) := by exact_mod_cast card_union_le _ _
    unfold price
    linarith only [ih,mul_le_mul_of_nonneg_left hc h]

lemma window (hℓ : 0 ≤ ℓ) (qs : List (Draw C)) (S : Finset C) (a : ℝ)
    (hc : (qs.length:ℝ) + 2 * collision qs ≤ ((S \ removed qs).card:ℝ) * a)
    (he : 49/100 * ℓ ≤ ((S \ removed qs).card:ℝ) * exp (-a)) :
    run (small (30/100 * ℓ)) qs S ≤ exp (-ℓ/30) := by
  refine Coupon.window qs S hℓ (he.trans ((jensen qs (S \ removed qs) (budget qs) a
    (fun i hi => budget_miss qs i (fun q hq => removed_atom qs q hq i (mem_sdiff.mp hi).2))
    ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => (bounds qs i).1))))
  rw [← total_cost] at hc
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans hc
  intro i _ _
  unfold budget
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  exact add_nonneg (q.pos i) (by positivity)

end Burden50
#print axioms Burden50.split
#print axioms Burden50.window
