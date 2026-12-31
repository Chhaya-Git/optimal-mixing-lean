module
public import BucketsT50

@[expose] public section

/-! Independent-edge exposure at a set of proposed centres.
The outer coefficients are fixed while the internal edges are sampled. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace CentresT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50 EdgesT50 HolesT50 BucketsT50 MissT50

variable [Fintype V] [Fintype C] {u A z : ℝ}
  {σ : V → C} {T W : Finset V} {α : V → C → ℝ}

def expense (α : V → C → ℝ) (T : Finset V) (u A R : ℝ) (v : V) :=
  (∑ i, α v i) + u * T.card + A/(R-2*A-2)*(u * T.card) ≤ R * Fintype.card C

omit [Fintype V] in
lemma budget (he : ∀ v ∈ W, expense α T u A R v) (σ : V → C) :
    DriftT50.budget (W ×ˢ (univ : Finset C)) A R (fun k => α k.1 k.2)
      (fun k => cost u σ T k.2) := by
  unfold DriftT50.budget
  rw [sum_product,sum_product,mul_sum,← sum_add_distrib,card_product,card_univ,Nat.cast_mul]
  calc
    _ ≤ ∑ _v ∈ W, R * Fintype.card C := by
      refine sum_le_sum fun v hv => ?_
      rw [sum_add_distrib,total]
      exact he _ hv
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) (hpu : exp (-u) ≤ 1-p)
    (ha : 0 ≤ A) (hR : 2*A+2 < R) (hz : 4*z ≤ exp (-R)*Fintype.card C)
    (h : W ⊆ T) (he : ∀ v ∈ W, expense α T u A R v) (hα : ∀ v ∈ W, ∀ i, 0 ≤ α v i)
    {B : Sample V → Prop}
    (hb : ∀ t, B t → ∀ v ∈ W, (∑ i, exp (-α v i) * ind (miss (holes σ T (v,i)) t)) ≤ z)
    (s : Sample V) :
    mean p (keys T).toList (fun t => ind (B t)) s ≤ exp (-(exp A * (W.card*z))/2) := by
  refine DriftT50.tail hp hp' (keys T).nodup_toList (sparse σ T _) (inside σ h univ)
    ha hR (budget he σ) (fun k hk => hα k.1 (mem_product.mp hk).1 _)
    (fun k _ => nonneg hu σ T k.2) (fun k _ => bound hu hpu σ T k) ?_ ?_ s
  · rw [card_product,card_univ,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) W.card)]
  intro t ht
  rw [sum_product]
  exact (sum_le_sum (hb t ht)).trans_eq (by rw [sum_const,nsmul_eq_mul])

end CentresT50
#print axioms CentresT50.budget
#print axioms CentresT50.tail
