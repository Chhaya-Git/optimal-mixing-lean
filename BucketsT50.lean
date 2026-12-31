module
public import HolesT50

@[expose] public section

/-! An upper bound on the logarithmic cost of missing each
colour. Summed over the palette it is independent of the proposal. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace BucketsT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open EdgesT50 HolesT50

variable [Fintype V] [Fintype C] {u : ℝ}

def cost (u : ℝ) (σ : V → C) (T : Finset V) (i : C) :=
  u * (bucket σ T i).card

omit [Fintype V] [Fintype C] in
lemma nonneg (hu : 0 ≤ u) (σ : V → C) (T : Finset V) (i : C) : 0 ≤ cost u σ T i := by
  unfold cost
  positivity

omit [Fintype V] in
lemma total (u : ℝ) (σ : V → C) (T : Finset V) :
    ∑ i, cost u σ T i = u * (T.card:ℝ) := by
  have he (i : C) : ((bucket σ T i).card:ℝ) = ∑ y ∈ T, if σ y = i then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [cost,he]
  rw [← mul_sum,sum_comm]
  simp

omit [Fintype C] in
lemma bound (hu : 0 ≤ u) (hp : exp (-u) ≤ 1-p) (σ : V → C) (T : Finset V) (k : V × C) :
    exp (-cost u σ T k.2) ≤ (1-p)^(holes σ T k).card := by
  have hs : (holes σ T k).card ≤ (bucket σ T k.2).card := card_image_le.trans card_erase_le
  have he := mul_le_mul_of_nonneg_left (show ((holes σ T k).card:ℝ) ≤ (bucket σ T k.2).card from Nat.cast_le.mpr hs) hu
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hp (holes σ T k).card)
  rw [← Real.exp_nat_mul,exp_le_exp,cost]
  linarith only [he]

end BucketsT50
#print axioms BucketsT50.total
#print axioms BucketsT50.bound
