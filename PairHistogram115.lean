module
public import Orbit115
public import Mass115
public import Opposite115

@[expose] public section

/-! Finite pairing probability for an arbitrary alphabet with an
involution. No asymptotics and no divisibility of class sizes are needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {I A : Type} [Fintype I] [Fintype A]
variable {J : Type} [Fintype J]

omit [Fintype A] in
theorem shuffle_reversal115 (e : J × Bool ≃ I) {R : A → A}
    (hr : Function.Involutive R) (f : I → A)
    (hp : 0 < shuffle115 f (opp115 e R)) (a : A) :
    emp115 f (R a) = emp115 f a := by
  have h : 0 < (univ.filter fun σ : Equiv.Perm I => opp115 e R (f ∘ σ)).card := by
    by_contra! hn
    rw [shuffle115,Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_div] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨σ,hσ⟩ := card_pos.mp h
  rw [←same_table115 (table_comp115 f σ)]
  exact ((mem_filter.mp hσ).2).symm hr a

theorem shuffle_bound115 [Nonempty I] (e : J × Bool ≃ I) {R : A → A}
    (hr : Function.Involutive R) (f : I → A) :
    shuffle115 f (opp115 e R) ≤
      ((Fintype.card I:ℝ)+1)^Fintype.card A *
      exp (-((Fintype.card I:ℝ)/2) * entropy (emp115 f)) := by
  have ht : 0 < (univ.filter fun g : I → A => table115 g = table115 f).card :=
    card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [shuffle_eq115,div_le_iff₀ (by positivity)]
  refine (opposite_bound115 e hr f).trans ?_
  let h := entropy (emp115 f)
  have hl := mul_le_mul_of_nonneg_left (type_lower115 f)
    (exp_pos (-((Fintype.card I:ℝ)/2) * h)).le
  rw [←exp_add,show -((Fintype.card I:ℝ)/2)*h +
      Fintype.card I * entropy (emp115 f) = (Fintype.card I:ℝ)/2 * h by dsimp [h];ring,
      ←mul_assoc,mul_comm (exp _)] at hl
  exact hl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.shuffle_reversal115
#print axioms PaperB.Overlap107.shuffle_bound115
