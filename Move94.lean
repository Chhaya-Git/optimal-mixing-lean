module
public import State94

@[expose] public section

namespace PaperB.Redraw93
open Finset Rare44

variable {V C : Type*} [Fintype C] [DecidableEq C]
    {c : V → C} {F : Finset V} {ℓ : ℝ}

/-- At an unrestricted centre, the event of a legal move is the
complement of having no alternative colour left after the redraw. -/
theorem change_eq (D : Lists c F) (G : Network V) (blank : C) (A : V → Finset C)
    (hl : 2 ≤ ℓ) (x : V) (h : A x = univ) :
    D.kernel G hl x (fun s => ind (canChange G blank A s x)) =
      D.chance G blank hl (retained G F) x := by
  have small (T : Finset C) : ind T.Nonempty = 1 - Coupon.small 0 T := by
    by_cases ht : T.Nonempty
    · have hp : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ht)
      rw [ind_pos ht,Coupon.small,ite_eq_right hp.not_ge,sub_zero]
    · rw [ind_neg ht,not_nonempty_iff_eq_empty.mp ht]
      simp [Coupon.small]
  simp only [canChange,alternatives,h,inter_univ,small]
  rw [Lists.chance, ← D.kernel_eq G blank hl x (Coupon.small 0)]
  unfold Lists.kernel
  rw [average_sub _ _ _ (fun _ => 1) (fun s => Coupon.small 0 (candidates G s blank ∅ x)),
    average_const]

theorem kernel_ind (D : Lists c F) (G : Network V) (hl : 2 ≤ ℓ) (x : V)
    (P : (V → C) → Prop) :
    0 ≤ D.kernel G hl x (fun s => ind (P s)) ∧
    D.kernel G hl x (fun s => ind (P s)) ≤ 1 := by
  unfold Lists.kernel
  constructor
  · exact (average_const _ _ _ 0).symm.le.trans
      (average_mono _ (fun s => ind_nonneg (P s)) _ _)
  · refine le_trans ?_ (average_const (D.draw hl) (retained G F x).toList c 1).le
    apply average_mono
    intro s
    by_cases hs : P s <;> simp [ind,hs]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.change_eq
#print axioms PaperB.Redraw93.kernel_ind
