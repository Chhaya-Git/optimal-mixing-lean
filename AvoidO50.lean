module
public import DrawO50

@[expose] public section

/-! Restricting one or more coordinates to avoid a colour increases the conditional mean of a function minimised by that colour. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace AvoidO50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k t m : ℕ} {ℓ β p r s : ℝ}

open DrawO50

def noneAt (i : C) (A : Finset I) (r : I → C) := ∀ x ∈ A, r x ≠ i

def mask (i : C) (A : Finset I) (f : (I → C) → ℝ) (r : I → C) :=
  if noneAt i A r then f r else 0

def minimal (i : C) (f : (I → C) → ℝ) :=
  ∀ (x : I) (r : I → C) (c : C), f (Function.update r x i) ≤ f (Function.update r x c)

variable {p : C → ℝ} {A : Finset I} {x : I} {f : (I → C) → ℝ}

lemma one (h : Law p) (i : C) (g : C → ℝ) (hg : ∀ c, g i ≤ g c) :
    (1-p i)*(∑ c, p c*g c) ≤ ∑ c, p c*(if c=i then 0 else g c) := by
  have hm := sum_le_sum (s:=univ) (fun c _ => mul_le_mul_of_nonneg_left (hg c) (h.nonneg c))
  rw [← sum_mul,h.total,one_mul] at hm
  have he : ∀ c, p c*(if c=i then 0 else g c) = p c*g c - (if c=i then p i*g i else 0) :=
    fun c => by by_cases hc : c=i <;> simp [hc]
  simp only [he,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  linarith only [mul_le_mul_of_nonneg_left hm (h.nonneg i)]

omit [Fintype I] [Fintype C] in
lemma unaffected (hx : x ∉ A) (r : I → C) (c : C) :
    noneAt i A (Function.update r x c) ↔ noneAt i A r := by
  have he : ∀ y ∈ A, Function.update r x c y = r y :=
    fun y hy => Function.update_of_ne (fun e : y = x => hx (e ▸ hy)) _ _
  unfold noneAt
  exact forall_congr' fun y => forall_congr' fun hy => by rw [he y hy]

lemma step (h : Law p) (hf : minimal i f) (hx : x ∉ A) :
    (1-p i)*E p (mask i A f) ≤ E p (mask i (insert x A) f) := by
  rw [← redraw h x,← redraw h x (mask i (insert x A) f),E,E,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (positive h _)
  have he (c : C) : noneAt i (insert x A) (Function.update r x c) ↔
      c ≠ i ∧ noneAt i A r := by
    rw [← unaffected hx r c]
    simp [noneAt]
  by_cases hr : noneAt i A r
  · simpa only [mask,unaffected hx,he,hr,and_true,ite_true,ne_eq,ite_not] using
      one h i (fun c => f (Function.update r x c)) (hf x r)
  simp [mask,unaffected hx,he,hr]

end AvoidO50
#print axioms AvoidO50.step
