module
public import AvoidO50

@[expose] public section

/-! The all-absent event and its effect on one Laplace factor. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace EmptyO50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}

open DrawO50 AvoidO50

def penalty (s : ℝ) (i : C) (r : I → C) :=
  if noneAt i univ r then exp (-s) else 1

variable {p : C → ℝ} {f : (I → C) → ℝ}

lemma le_one (h : Law p) (i : C) : p i ≤ 1 :=
  (single_le_sum (fun j _ => h.nonneg j) (mem_univ i)).trans_eq h.total

lemma avoid (h : Law p) (hf : minimal i f) (A : Finset I) :
    (1-p i)^A.card * E p f ≤ E p (mask i A f) := by
  induction A using Finset.induction_on with
  | empty => simp [E,mask,noneAt]
  | @insert x A hx ih =>
    rw [card_insert_of_notMem hx,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (le_one h i))).trans (step h hf hx)

lemma laplace (h : Law p) (hf : minimal i f) (hs : 0 ≤ s) :
    E p (fun r => penalty s i r*f r) ≤
      (1-(1-exp (-s))*(1-p i)^Fintype.card I)*E p f := by
  have hv := avoid h hf univ
  rw [card_univ] at hv
  have he : E p (fun r => penalty s i r*f r) =
      E p f - (1-exp (-s))*E p (mask i univ f) := by
    rw [E,E,E,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : noneAt i univ r <;> simp [penalty,mask,hr]
    ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hv
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hs)))]

end EmptyO50
#print axioms EmptyO50.avoid
#print axioms EmptyO50.laplace
