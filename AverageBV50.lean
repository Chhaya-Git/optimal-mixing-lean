module
public import OrbitBV50

@[expose] public section

/-! Average the probability bound over all initial deals. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace AverageBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open EdgeBL50 OrbitBV50 PermutationBV50

variable {u : V → I} {o : I}

lemma average {Y Z : Type*} [Fintype Y] [Fintype Z] (P : Y → Prop) (Q : Y → Z → Prop)
    (σ : Z → Equiv.Perm Y) (h : ∀ y z, P (σ z y) ↔ Q y z)
    (hy : 0 < (Fintype.card Y:ℝ)) (hz : 0 < (Fintype.card Z:ℝ))
    (hb : ∀ y, ((univ.filter (Q y)).card:ℝ)/Fintype.card Z ≤ B) :
    ((univ.filter P).card:ℝ)/Fintype.card Y ≤ B := by
  have hs : ((univ.filter P).card:ℝ)*Fintype.card Z =
      ∑ y, ((univ.filter (Q y)).card:ℝ) := by
    conv => lhs;rw [mul_comm,← nsmul_eq_mul,← card_univ,← sum_const]
    have hi (R : Y → Prop) : ((univ.filter R).card:ℝ) = ∑ y, if R y then (1:ℝ) else 0 := by
      rw [← sum_filter];simp
    have hj (y : Y) : ((univ.filter (Q y)).card:ℝ) = ∑ z, if Q y z then (1:ℝ) else 0 := by
      rw [← sum_filter];simp
    simp only [hi,hj]
    conv => rhs;rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp (σ z) (fun y => if P y then (1:ℝ) else 0)]
    simp only [h]
  rw [div_le_iff₀ hy]
  apply le_of_mul_le_mul_right _ hz
  rw [hs]
  refine (sum_le_sum fun y _ => (div_le_iff₀ hz).mp (hb y)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul];ring

theorem transfer (ho : ∀ x ∈ X, u x=o) (h : Fintype.card V*d=2*m)
    (ha : ∀ e : Deals V d m, ((fails a L A (labels X u e)).card:ℝ) /
       Fintype.card (Equiv.Perm (Exterior X d)) ≤ B) :
    prob (fun e : Deals V d m => exceeds a L A (labels X u e)) ≤ B := by
  refine average (Z:=Equiv.Perm (Exterior X d)) _ (fun e (σ : Equiv.Perm (Exterior X d)) => exceeds a L A (labels X u e ∘ σ)) (permute m)
    (fun e σ => ?_) (SlotsBF50.nonempty h) ?_ ?_
  · rw [rotate ho]
  · rw [Fintype.card_perm]
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  intro y
  convert ha y using 1
  congr 2
  first | exact Subsingleton.elim _ _ | apply congrArg Finset.card; exact SwapBO50.filters (fun _ => Iff.rfl)

end AverageBV50
#print axioms AverageBV50.transfer
