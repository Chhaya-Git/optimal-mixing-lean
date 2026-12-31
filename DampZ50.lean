module
public import ExchangeZ50

@[expose] public section

/-! Add the penalties one at a time and use the insertion
bound for the next edge under the current weight. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace DampZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open CompareZ50 ExchangeZ50

def mask (F : Links V) (f : V × V → ℝ) (e : V × V) := if e ∈ F then f e else 1

variable {f : V × V → ℝ} {F : Links V} {e : V × V}

lemma masked (hf : supported T f) (F : Links V) : supported T (mask F f) := by
  constructor
  · intro x
    by_cases h : x ∈ F
    · simpa [mask,h] using hf.1 x
    simp [mask,h]
  intro x h
  simp [mask,hf.2 x h]

omit [Fintype V] in
lemma update (he : e ∉ F) (f : V × V → ℝ) (D : Links V) :
    weight (mask (insert e F) f) D =
      weight (mask F f) D - (1-f e)*(if e ∈ D then weight (mask F f) D else 0) := by
  have hx (i : V × V) (h : i ≠ e) : mask (insert e F) f i = mask F f i := by simp [mask,h]
  by_cases h : e ∈ D
  · have ht := prod_congr (s₁:=D.erase e) rfl (fun x hx' => hx x (mem_erase.mp hx').1)
    have h₁ : mask (insert e F) f e = f e := by simp [mask]
    have h₂ : mask F f e = 1 := by simp [mask,he]
    rw [ite_eq_left h,weight,weight,← mul_prod_erase _ (mask (insert e F) f) h,
      ← mul_prod_erase _ (mask F f) h,ht,h₁,h₂]
    ring
  rw [ite_eq_right h,mul_zero,sub_zero]
  exact prod_congr rfl (fun i hi => hx i (by rintro rfl; exact h hi))

lemma partition_update (he : e ∉ F) (f : V × V → ℝ) (d : ℕ) :
    partition V d (mask (insert e F) f) =
      partition V d (mask F f) - (1-f e)*hit V d (mask F f) e := by
  rw [partition,partition,hit,sum_filter,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun D _ => update he f D

theorem step (hf : supported T f) (he : e ∉ F) (ht : e ∈ keys T)
    (hn : 0 < Fintype.card V) (hd : 0 < d) :
    partition V d (mask (insert e F) f) ≤
      exp (-rate (Fintype.card V) d T.card * (1-f e)) * partition V d (mask F f) := by
  rw [partition_update he]
  have hu := charge (masked hf F) ht (by simp [mask,he]) hn hd
  have hp : 0 ≤ partition V d (mask F f) :=
    sum_nonneg (fun D _ => nonneg (masked hf F) D)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) hp)
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (hf.1 e).2)]

end DampZ50
#print axioms DampZ50.partition_update
#print axioms DampZ50.step
