module
public import Graph55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

variable {A B : Type*} {p : Ω → A} {q : Ω → B} {i j : Ω}

def denom (μ : Ω → ℝ) (p : Ω → A) (i : Ω) :=
  ∑ j, if p j = p i then μ j else 0

def K (μ : Ω → ℝ) (p : Ω → A) (i j : Ω) :=
  (if p j = p i then μ j else 0) / denom μ p i

def avg (μ : Ω → ℝ) (p : Ω → A) (f : Ω → ℝ) (i : Ω) :=
  mean (K μ p i) f

lemma strict (h : ∀ j, 0 < μ j) (p : Ω → A) (i : Ω) :
    0 < denom μ p i := by
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ i,?_⟩
  · split
    exacts [(h j).le,le_rfl]
  simp [h]

lemma stoch (h : ∀ j, 0 < μ j) (p : Ω → A) (i : Ω) :
    ∑ j, K μ p i j = 1 := by
  unfold K
  rw [← sum_div]
  exact div_self (strict h p i).ne'

lemma nn (h : ∀ j, 0 < μ j) (p : Ω → A) (i j : Ω) :
    0 ≤ K μ p i j := by
  refine div_nonneg ?_ (strict h p i).le
  split
  exacts [(h j).le,le_rfl]

lemma matchK (h : K μ p i j ≠ 0) : p j = p i := by
  by_contra e
  simp [K,e] at h

lemma con (e : p i = p j) (μ : Ω → ℝ) : K μ p i = K μ p j := by
  funext x
  simp only [K,denom,e]

lemma balance (μ : Ω → ℝ) (p : Ω → A) (i j : Ω) :
    μ i * K μ p i j = μ j * K μ p j i := by
  by_cases e : p i = p j
  · simp only [K,denom,e,ite_true]
    ring
  simp [K,e,Ne.symm e]

lemma preserve (h : ∀ j, 0 < μ j) (p : Ω → A) (f : Ω → ℝ) :
    mean μ (avg μ p f) = mean μ f := by
  unfold avg mean
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul]
  simp_rw [balance μ p _ j,← mul_sum,stoch h,mul_one]

end Local56
