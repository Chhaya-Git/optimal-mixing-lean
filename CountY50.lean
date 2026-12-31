module
public import SliceY50

@[expose] public section

/-! Bound the number of labelled degree sequences by a product
of geometric sums. No enumeration formula is required. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace CountY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 DegreeY50 ProfileY50 SliceY50

def profiles (V : Type*) [Fintype V] (m : ℕ) := (layer V m).image deg

lemma total {f : V → ℕ} (h : f ∈ profiles V m) : ∑ v, f v = 2*m := by
  obtain ⟨D,hD,rfl⟩ := mem_image.mp h
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hD
  exact (handshake h₁).trans (by rw [h₂])

lemma subset : profiles V m ⊆ Fintype.piFinset (fun _ : V => range (Fintype.card V + 1)) := by
  intro f h
  obtain ⟨D,_,rfl⟩ := mem_image.mp h
  exact Fintype.mem_piFinset.mpr fun v => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))

lemma geometric (hd : 0 < d) (k : ℕ) :
    (∑ i ∈ range k, exp (-(1/(d:ℝ))) ^ i) ≤ (d:ℝ)+1 := by
  let p := exp (-(1/(d:ℝ)))
  have hp : 1/((d:ℝ)+1) ≤ 1-p := by
    have hd' : 0 < (d:ℝ) := by positivity
    have h₁ : p ≤ (d:ℝ)/(d+1) := by
      rw [show p = 1/exp (1/(d:ℝ)) by simp [p,exp_neg],div_le_div_iff₀ (exp_pos _) (by positivity)]
      have he := mul_le_mul_of_nonneg_left (add_one_le_exp (1/(d:ℝ))) hd'.le
      rw [mul_add,mul_one,mul_one_div_cancel hd'.ne'] at he
      linarith
    linarith only [h₁,show 1/((d:ℝ)+1)+(d:ℝ)/(d+1) = 1 by field_simp; ring]
  apply le_of_mul_le_mul_right _ ((by positivity : (0:ℝ) < 1/(d+1)) |>.trans_le hp)
  rw [geom_sum_mul_neg]
  refine le_trans (sub_le_self _ (by positivity)) ?_
  exact (div_le_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp hp |>.trans_eq (mul_comm _ _)

theorem count (hd : 0 < d) (h : Fintype.card V*d = 2*m) :
    ((profiles V m).card:ℝ) ≤ exp (Fintype.card V) * ((d:ℝ)+1)^Fintype.card V := by
  let p := exp (-(1/(d:ℝ)))
  have hp : 0 < p := exp_pos _
  have he (f : V → ℕ) (hf : f ∈ profiles V m) :
      (∏ v, p ^ f v) = exp (-(Fintype.card V:ℝ)) := by
    rw [prod_pow_eq_pow_sum,total hf,← h]
    unfold p
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun f => ∏ v, p ^ f v)
    (subset (V:=V) (m:=m)) (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,
    ← prod_univ_sum _ (fun _ : V => fun i : ℕ => p ^ i),prod_const,card_univ] at ht
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at ht
  rw [mul_comm]
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (geometric hd _) _) (exp_pos _).le)

end CountY50
#print axioms CountY50.geometric
#print axioms CountY50.count
