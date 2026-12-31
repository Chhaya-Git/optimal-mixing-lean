module
public import HyperN50

@[expose] public section

/-! Variance of the count of selected elements in a specified row. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace MomentN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

variable {I : Type*} {S X : Finset I} {i j : I}

def hit (X D : Finset I) := ∑ i ∈ X, ind (i ∈ D)

lemma expand (X S : Finset I) (m : ℕ) :
    (∑ D ∈ S.powersetCard m, hit X D ^ 2) =
      ∑ i ∈ X, ∑ j ∈ X, ∑ D ∈ S.powersetCard m, ind (i ∈ D)*ind (j ∈ D) := by
  simp only [hit,pow_two,sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable (hm : 2 ≤ m) (hk : m ≤ S.card)
include hm

omit hk in
lemma mean (hx : X ⊆ S) :
    (∑ D ∈ S.powersetCard m, hit X D) =
      (S.powersetCard m).card * (X.card*((m:ℝ)/S.card)) := by
  unfold hit
  rw [sum_comm,sum_congr rfl (fun _ hi => HyperN50.first (hx hi) (by omega : 1 ≤ m)),
    sum_const,nsmul_eq_mul]
  ring

include hk

lemma pair (hi : i ∈ S) (hj : j ∈ S) :
    (∑ D ∈ S.powersetCard m, ind (i ∈ D)*ind (j ∈ D)) ≤
      (S.powersetCard m).card * ((m:ℝ)/S.card)^2 +
        if i=j then (S.powersetCard m).card * ((m:ℝ)/S.card) else 0 := by
  by_cases he : i=j
  · subst j
    have hu : ∀ D : Finset I, ind (i ∈ D)*ind (i ∈ D) = ind (i ∈ D) :=
      fun D => by by_cases h : i ∈ D <;> simp [h,ind]
    simp only [hu,ite_true,HyperN50.first hi (show 1 ≤ m by omega)]
    exact le_add_of_nonneg_left (by positivity)
  rw [ite_eq_right he,add_zero]
  exact HyperN50.second hi hj he hm hk

lemma square (hx : X ⊆ S) :
    (∑ D ∈ S.powersetCard m, hit X D ^ 2) ≤
      (S.powersetCard m).card * ((X.card*((m:ℝ)/S.card))^2 + X.card*((m:ℝ)/S.card)) := by
  rw [expand]
  refine le_trans (sum_le_sum fun _ hi => sum_le_sum fun _ hj =>
    pair hm hk (hx hi) (hx hj)) ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
  rw [sum_congr rfl (fun i hi => ite_eq_left hi),sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem variance (hx : X ⊆ S) (hp : p = X.card*((m:ℝ)/S.card)) :
    (∑ D ∈ S.powersetCard m, (hit X D - p)^2) ≤ (S.powersetCard m).card * p := by
  have h₁ := mean hm hx
  have h₂ := square hm hk hx
  rw [← hp] at h₁ h₂
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← sum_mul,← mul_sum,h₁]
  linarith

end MomentN50
#print axioms MomentN50.variance
