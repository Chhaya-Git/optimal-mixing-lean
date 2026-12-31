module
public import Truncated90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

def dataWeight (blank : α) (r : ℝ) (c : V → α) :=
  exp (-r*((exterior c blank).card:ℝ)) *
    (1/((Fintype.card α:ℝ)-1))^((exterior c blank)ᶜ.card)

/-- Charge a colour only on an active vertex. The blank letter gets
weight exp(-r), independently at each vertex. -/
theorem weight_total (V : Type*) [Fintype V] (blank : α) (r : ℝ)
    (hp : 2 ≤ Fintype.card α) :
    (∑ c : V → α, dataWeight blank r c) = (exp (-r)+1)^Fintype.card V := by
  let a := 1/((Fintype.card α:ℝ)-1)
  let w (i : α) := if i = blank then exp (-r) else a
  have hw : (∑ i, w i) = exp (-r)+1 := by
    rw [← add_sum_erase _ _ (mem_univ blank)]
    have h : ∀ i ∈ univ.erase blank, w i = a := by
      intro i hi
      simp [w,(mem_erase.mp hi).1]
    have hn : (Fintype.card α:ℝ)-1 ≠ 0 := by
      have h2 : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hp
      linarith
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
        card_univ,Nat.cast_sub (by omega),Nat.cast_one]
    simp [w,a,hn]
  have he (c : V → α) : dataWeight blank r c = ∏ x, w (c x) := by
    let B := exterior c blank
    have h₁ : ∀ x ∈ B, w (c x) = exp (-r) := by
      intro x hx
      simp [w,(mem_filter.mp hx).2]
    have h₂ : ∀ x ∈ Bᶜ, w (c x) = a := by
      intro x hx
      have h : c x ≠ blank := by simpa [B,exterior] using hx
      simp [w,h]
    rw [← prod_mul_prod_compl B,prod_congr rfl h₁,prod_congr rfl h₂,prod_const,prod_const,
        ← exp_nat_mul,mul_comm (B.card:ℝ)]
    rfl
  simp only [he]
  rw [DrawO50.factor (fun _ : V => w)]
  simp [hw]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.weight_total
