module
public import ModeY50

@[expose] public section

/-! An elementary lower bound for the probability of regularity.
It is strong enough for the independent-edge exposure estimate. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace RegularityY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 ModeY50 SliceY50 PatternY50

lemma cost (h : Data n d k m) (hd : 16 ≤ d) :
    ((k:ℝ)+1) * exp d * (exp n * ((d:ℝ)+1)^n) ≤ exp (3*n*log d) := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hd₀ : 16 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd₁ : (d:ℝ) ≤ n := by exact_mod_cast h.degree.le
  have hk : (k:ℝ) ≤ (n:ℝ)^2 := by
    have he := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    rw [← h.edges] at he
    exact_mod_cast (show k ≤ n^2 by rw [sq]; omega)
  have ht : (k:ℝ)+1 ≤ exp n ^ 2 := by
    exact le_trans (by linarith) (pow_le_pow_left₀ (by positivity) (add_one_le_exp n) 2)
  have h₁ : exp 4 ≤ 81 := by
    rw [show (4:ℝ)=(4:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le
      (show exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) 4).trans (show (3:ℝ)^4 ≤ 81 by norm_num)
  have h₂ : exp 4 * ((d:ℝ)+1) ≤ (d:ℝ)^3 := by
    have ht₁ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (d:ℝ)+1)
    have ht₂ : (16:ℝ)^2 ≤ (d:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hd₀ _
    linarith only [ht₁,hd₀,mul_le_mul_of_nonneg_right ht₂ (Nat.cast_nonneg (α:=ℝ) d)]
  calc
    _ ≤ exp n ^ 2 * exp n * (exp n * ((d:ℝ)+1)^n) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul ht (exp_le_exp.mpr hd₁) (exp_pos _).le (by positivity)) (by positivity)
    _ = (exp 4 * ((d:ℝ)+1))^n := by
      have he : exp 4 ^ n = exp n ^ 4 := by
        rw [← exp_nat_mul,← exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [mul_pow,he]
      ring
    _ ≤ ((d:ℝ)^3)^n := pow_le_pow_left₀ (by positivity) h₂ _
    _ = _ := by
      rw [← pow_mul,show 3*(n:ℝ)=((3*n:ℕ):ℝ) by push_cast; ring,exp_nat_mul,
        exp_log (by linarith : 0 < (d:ℝ))]

theorem lower (hd : 16 ≤ d) (hn : d < Fintype.card V) (hm : Fintype.card V*d = 2*m) :
    exp (-(3*Fintype.card V*log d)) ≤ (regular V d).card *
      weight ((d:ℝ)/Fintype.card V) (GraphY50.all V).card m := by
  let n := Fintype.card V
  let k := (GraphY50.all V).card
  let p := (d:ℝ)/n
  have h : Data n d k m := ⟨by unfold n; omega,hn,DegreeY50.complete,hm⟩
  have hn' : 0 < n := by unfold n; omega
  have hp : p < 1 := (div_lt_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast hn)
  have hw : 0 ≤ weight p k m := by
    have := sub_pos.mpr hp
    unfold weight p
    positivity
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have ht := LayerY50.count (by omega : 0 < d) hm
  calc
    1 ≤ ((k:ℝ)+1)*exp d * MassY50.bin p k m := ModeY50.lower h
    _ ≤ ((k:ℝ)+1)*exp d * ((exp n * ((d:ℝ)+1)^n * (regular V d).card)*weight p k m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hw) (by positivity)
    _ = (regular V d).card * weight p k m *
        (((k:ℝ)+1)*exp d * (exp n * ((d:ℝ)+1)^n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cost h hd) (mul_nonneg (Nat.cast_nonneg _) hw)

end RegularityY50
#print axioms RegularityY50.lower
