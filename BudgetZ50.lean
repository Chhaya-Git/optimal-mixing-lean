module
public import FarZ50

@[expose] public section

/-! The histogram and the ambient colouring cost fit inside each margin. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace BudgetZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
open WindowZ50
variable (H : Range n d q ℓ) (hQ : 0 < Q) (hq : Q ≤ 4*d)
include H hQ hq

omit hQ in
lemma hist : (Q:ℝ)^2 * (1+2*log ((n:ℝ)*d+1)) ≤ n := by
  have hn := H.data.hn
  have hd := H.data.hd
  have h₁ : (d:ℝ)^3 ≤ √n :=
    Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact H.size)
  have h₂ : 1000 ≤ (d:ℝ) := H.data.hl.trans H.data.high
  have h₃ : 1 ≤ √n := Real.one_le_sqrt.mpr (by linarith [H.data.order])
  have h₄ : 9*(Q:ℝ)^2 ≤ √n := by
    have hu : (Q:ℝ) ≤ 4*d := by exact_mod_cast hq
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (d:ℝ)),
      pow_le_pow_left₀ (Nat.cast_nonneg Q) hu 2,sq_nonneg (d:ℝ)]
  have h₅ : 1+2*log ((n:ℝ)*d+1) ≤ 9*√n := by linarith [BudgetF50.log_count H]
  linarith only [mul_le_mul_of_nonneg_left h₅ (sq_nonneg (Q:ℝ)),
    mul_le_mul_of_nonneg_right h₄ (Real.sqrt_nonneg n),Real.sq_sqrt hn.le]

lemma entropy : log Q ≤ ℓ+3 := by
  have hd := H.data.hd
  have he : (Q:ℝ) ≤ 4*d := by exact_mod_cast hq
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr hQ),exp_add,H.data.log]
  linarith only [he,mul_le_mul_of_nonneg_left (add_one_le_exp 3) hd.le]

theorem early (hk : 99/100*(q:ℝ) ≤ k) (hk' : k ≤ q) :
    BoundQ50.total n d Q k (threshold ℓ) (99/100) (99/100) (ceiling k q ℓ 1) ℓ 10 ≤
      -((n:ℝ)*ℓ/100) := by
  have hf := NearZ50.rate_bound H hk
  have hv := mul_le_mul (show 989/1000 ≤ 99/100-allowance ℓ by linarith [(counted H).1]) hf
    (by linarith [H.excess,H.data.hℓ]) (by linarith [(counted H).1])
  have hu : 49/100*((d:ℝ)/q) ≤ (d:ℝ)*(99/100)^2/(2*k) := by
    have hq := H.hq
    have hd := H.data.hd
    have h₁ : 0 < (k:ℝ) := by linarith
    field_simp
    linarith only [(Nat.cast_le.mpr hk' : (k:ℝ) ≤ q),hq]
  have he := H.excess
  unfold gap limit at hv he
  unfold BoundQ50.total
  have ht : log Q + log 2 + 8 - (d:ℝ)*(99/100)^2/(2*k) -
      (99/100-allowance ℓ)*rate d k (threshold ℓ) 10 (ceiling k q ℓ 1) ≤ -(ℓ/100)-1 := by
    linarith only [hv,hu,he,entropy H hQ hq,H.log.2,H.data.min,log_nonneg (by norm_num : (1:ℝ) ≤ 2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hist H hq,mul_le_mul_of_nonneg_left ht H.data.hn.le]

theorem late (hk : (q:ℝ)/5 ≤ k) :
    BoundQ50.total n d Q k (threshold ℓ) 0 (tiny ℓ) (ceiling k q ℓ (999/1000)) ℓ 10 ≤
      -((n:ℝ)*ℓ/100) := by
  have ht : log Q + log 2 + 8 - (tiny ℓ-allowance ℓ) *
      rate d k (threshold ℓ) 10 (ceiling k q ℓ (999/1000)) ≤ -(ℓ/100)-1 := by
    linarith only [FarZ50.payment H hk,entropy H hQ hq,H.data.hl,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  simp only [BoundQ50.total,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,sub_zero]
  linarith only [hist H hq,mul_le_mul_of_nonneg_left ht H.data.hn.le]

end BudgetZ50
#print axioms BudgetZ50.early
#print axioms BudgetZ50.late
