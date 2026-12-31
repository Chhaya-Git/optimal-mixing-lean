module
public import LayerN50

@[expose] public section

/-! An elementary lower estimate on the cardinality of the fixed-size layer via the binomial mode. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EdgesT50 GraphY50 DegreeY50 SliceY50 EnsembleY50 CountY50
namespace MassN50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ p u r : ℝ}

open ModeY50

variable (H : Data n d k m)
include H

lemma factor : ((k:ℝ)+1)*exp d ≤ exp (3*n) := by
  have hk : (k:ℝ) ≤ (n:ℝ)^2 := by
    have he := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    rw [← H.edges] at he
    exact_mod_cast (show k ≤ n^2 by rw [sq]; omega)
  have ht : (k:ℝ)+1 ≤ exp n ^ 2 := by
    exact le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (pow_le_pow_left₀ (by positivity) (add_one_le_exp n) 2)
  refine (mul_le_mul ht (exp_le_exp.mpr (Nat.cast_le.mpr H.degree.le))
    (exp_pos _).le (by positivity)).trans_eq ?_
  rw [pow_two,← exp_add,← exp_add]
  exact congrArg exp (by ring)

lemma decay (hs : (d:ℝ)^2 ≤ n) :
    (1-(d:ℝ)/n)^(k-m) ≤ exp ((n:ℝ)-m) := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast H.min
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : (d:ℝ) ≤ n := by exact_mod_cast H.degree.le
  have h₁ : 2*(k:ℝ) = (n:ℝ)*(n-1) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by have := H.min; omega : 1 ≤ n),Nat.cast_one]
      using congrArg Nat.cast (α:=ℕ) (β:=ℝ) H.edges
  have h₂ : (n:ℝ)*d = 2*(m:ℝ) := by exact_mod_cast H.total
  have hu : 1-(d:ℝ)/n ≤ exp (-(d:ℝ)/n) := by rw [neg_div]; linarith [add_one_le_exp (-((d:ℝ)/n))]
  refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn').mpr hd)) hu (k-m)) ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_sub (ModeY50.count H)]
  field_simp
  linarith only [congrArg (fun x => x*(d:ℝ)) h₁,congrArg (fun x => x*(d:ℝ)) h₂,
    congrArg (fun x => x*(n:ℝ)) h₂,mul_le_mul_of_nonneg_right hs hn'.le,
    mul_le_mul_of_nonneg_right hd hn'.le]

theorem lower (hs : (d:ℝ)^2 ≤ n) :
    exp m ≤ (k.choose m:ℝ)*exp (4*n)*((d:ℝ)/n)^m := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := H.min; omega)
  have hp : (d:ℝ)/n ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr H.degree.le)
  have hu := ModeY50.lower H
  unfold MassY50.bin PatternY50.weight at hu
  have hw : 0 ≤ 1-(d:ℝ)/n := sub_nonneg.mpr hp
  have ht := hu.trans (mul_le_mul (factor H) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (decay H hs) (by positivity : 0 ≤ ((d:ℝ)/n)^m))
    (Nat.cast_nonneg _)) (by positivity) (exp_pos _).le)
  refine le_trans (le_mul_of_one_le_right (exp_pos (m:ℝ)).le ht) ?_
  have he : exp (4*(n:ℝ)) = exp m * exp (3*n) * exp ((n:ℝ)-m) := by
    rw [← exp_add,← exp_add]
    exact congrArg exp (by ring)
  rw [he]
  exact le_of_eq (by ring)

end MassN50
#print axioms MassN50.lower
