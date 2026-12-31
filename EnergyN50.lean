module
public import PartitionN50

@[expose] public section

/-! The second moment estimate prevents a large loss from the degree weights. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace EnergyN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

open PartitionN50 BellN50

def energy (d : ℕ) (D : Links V) :=
  ∑ v, ((deg D v:ℝ)-d)^2/d

lemma tangent (d : ℕ) (D : Links V) :
    (Fintype.card V:ℝ) - energy d D + 1 ≤ score d (deg D)*exp (Fintype.card V) := by
  have he : score d (deg D) = exp (-energy d D) := by
    unfold score point energy
    rw [← exp_sum,← sum_neg_distrib]
    simp only [neg_div]
  rw [he,← exp_add,add_comm (-(energy d D))]
  exact add_one_le_exp _

variable (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V) (h : Fintype.card V*d = 2*m)
include hd hn h

lemma total :
    (∑ D ∈ layer V m, energy d D) ≤ (layer V m).card * (Fintype.card V:ℝ) := by
  unfold energy
  rw [sum_comm]
  have he (v : V) : (∑ D ∈ layer V m, ((deg D v:ℝ)-d)^2/d) ≤ (layer V m).card := by
    rw [← sum_div,div_le_iff₀ (by positivity : 0 < (d:ℝ))]
    exact RowN50.variance hd hn h v
  refine le_trans (sum_le_sum fun v _ => he v) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]

theorem lower :
    ((layer V m).card:ℝ) ≤ (∑ D ∈ layer V m, score d (deg D))*exp (Fintype.card V) := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun D _ => tangent d D)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith only [total hd hn h]

end EnergyN50
#print axioms EnergyN50.lower
