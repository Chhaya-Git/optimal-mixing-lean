module
public import MissT50

@[expose] public section

/-! Exponential moment of a weighted count of missed sets.
Every trial may occur in two of the sets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace LaplaceT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

open BitsT50 MissT50

def factor (a : ℝ) (S : Finset E) (s : Bits E) :=
  exp ((-a/2) * ind (miss S s))

def Sparse (A : Finset I) (l : List E) (S : I → Finset E) :=
  ∀ e ∈ l, ∃ i j : I, ∀ k ∈ A, k ≠ i → k ≠ j → e ∉ S k

variable {l : List E} {A : Finset I} {S : I → Finset E} {w : I → ℝ}

lemma two (h : Sparse A l S) (w : I → ℝ) :
    FinnerT50.Two A l (fun i => factor (w i) (S i)) := by
  intro e he
  obtain ⟨i,j,hij⟩ := h e he
  refine ⟨i,j,fun k hk hi hj s t ht => ?_⟩
  have hst := MissT50.skip (hij k hk hi hj) s t ht
  simp only [factor,hst]

variable (hp : 0 ≤ p) (hp' : p ≤ 1)
include hp hp'

lemma each (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : l.Nodup) {T : Finset E} (hT : ∀ e ∈ T, e ∈ l) (s : Bits E) :
    mean p l (fun t => (factor a T t)^2) s ≤ exp ((-a/2)*(1-p)^T.card) := by
  have hb (t : Bits E) : (factor a T t)^2 ≤ 1 + (-a/2)*ind (miss T t) := by
    rw [factor,pow_two,← exp_add]
    by_cases h : miss T t
    · rw [ind_pos h,show (-a/2)*1 + (-a/2)*1 = -a by ring]
      linarith only [laplace ha ha']
    simp [ind_neg h]
  refine (mono hp hp' hb l s).trans ?_
  rw [add,const,mul,probability hd hT,add_comm]
  exact add_one_le_exp _

theorem moment (hd : l.Nodup) (h : Sparse A l S)
    (hS : ∀ i ∈ A, ∀ e ∈ S i, e ∈ l) (hw : ∀ i ∈ A, 0 ≤ w i ∧ w i ≤ 1) (s : Bits E) :
    (mean p l (fun t => ∏ i ∈ A, factor (w i) (S i) t) s)^2 ≤
      exp ((-1/2) * ∑ i ∈ A, w i * (1-p)^(S i).card) := by
  have ht := FinnerT50.joint hp hp' (two h w) (fun i _ t => (exp_pos _).le) s
  refine ht.trans ?_
  rw [mul_sum,Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => nn hp hp' (fun _ => sq_nonneg _) l s) (fun i hi => ?_)
  rw [← mul_assoc,show (-1/2) * w i = -w i/2 by ring]
  exact each hp hp' (hw i hi).1 (hw i hi).2 hd (hS i hi) s

end LaplaceT50
#print axioms LaplaceT50.each
#print axioms LaplaceT50.moment
