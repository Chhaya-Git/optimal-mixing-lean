module
public import RootBound116

@[expose] public section

/-! Second moment of the sum of the same test function over all slots
of a word. The identities use just the one- and two-position masses.
No independence assumption is imposed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {A : Type} [Fintype A] [DecidableEq A] {d : ℕ} {π : (Fin d → A) → ℝ}
  {S : Finset A} {D : ℝ} {F : A → A → ℝ}

theorem slot_one117 (i : Fin d)
    (h : ∀ b, (∑ z, if z i = b then π z else 0) = if b ∈ S then 1/D else 0)
    (f : A → ℝ) :
    (∑ z, π z * f (z i)) = (∑ b ∈ S, f b) / D := by
  calc
    _ = ∑ b, (∑ z, if z i = b then π z else 0) * f b := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      simp [ite_mul]
    _ = _ := by
      simp only [h,ite_mul,zero_mul,←sum_filter]
      rw [show univ.filter (fun b => b ∈ S) = S by ext; simp,←mul_sum]
      ring

theorem slot_pair117 (i j : Fin d)
    (h : ∀ b c, (∑ z, if z i = b ∧ z j = c then π z else 0) =
      if b ∈ S ∧ c ∈ S then F b c / D else 0)
    (f : A → ℝ) :
    (∑ z, π z * (f (z i) * f (z j))) = (∑ b ∈ S, ∑ c ∈ S, f b * f c * F b c) / D := by
  calc
    _ = ∑ b, ∑ c, (∑ z, if z i = b ∧ z j = c then π z else 0) * (f b * f c) := by
      simp only [sum_mul]
      conv_rhs =>
        arg 2; ext b; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      simp [ite_mul,ite_and]
    _ = _ := by
      simp_rw [h]
      have hs : univ.filter (fun b => b ∈ S) = S := by ext; simp
      rw [sum_div]
      conv_rhs =>
        rw [←hs,sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ S
      · simp only [hb,true_and,ite_true,ite_mul,zero_mul,←sum_filter,hs,sum_div]
        exact sum_congr rfl fun c _ => by ring
      simp [hb]

theorem covariance117 (hd : 0 < d)
    (h₁ : ∀ i b, (∑ z, if z i = b then π z else 0) = if b ∈ S then 1/D else 0)
    (h₂ : ∀ i j, i ≠ j → ∀ b c, (∑ z, if z i = b ∧ z j = c then π z else 0) =
      if b ∈ S ∧ c ∈ S then F b c / D else 0)
    (f : A → ℝ) :
    (∑ z, π z * (∑ i, f (z i))^2) = (d:ℝ)/D *
      ((∑ b ∈ S, (f b)^2) + (d-1:ℝ) * ∑ b ∈ S, ∑ c ∈ S, f b * f c * F b c) := by
  let E (i j : Fin d) := ∑ z, π z * (f (z i) * f (z j))
  have ha (i : Fin d) : E i i = (∑ b ∈ S, (f b)^2) / D := by
    simpa only [E,sq] using slot_one117 i (h₁ i) (fun a => f a * f a)
  have he (i : Fin d) : ∑ j, E i j = (∑ b ∈ S, (f b)^2)/D +
      ((d:ℝ)-1) * ((∑ b ∈ S, ∑ c ∈ S, f b * f c * F b c)/D) := by
    have ho (j : Fin d) (hj : j ∈ univ.erase i) :=
      slot_pair117 i j (h₂ i j (mem_erase.mp hj).1.symm) f
    rw [←add_sum_erase _ _ (mem_univ i),ha,sum_congr rfl ho,sum_const,
      nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      Nat.cast_sub hd,Nat.cast_one]
  calc
    _ = ∑ i, ∑ j, E i j := by
      conv_lhs =>
        arg 2; ext z
        rw [sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_sum,E]
      rw [sum_comm]
    _ = _ := by
      simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.slot_one117
#print axioms PaperB.Overlap107.slot_pair117
#print axioms PaperB.Overlap107.covariance117

