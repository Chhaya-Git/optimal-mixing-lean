module
public import Codec99

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real Penalty87 Flags.Secant.Adaptive Relation
set_option maxHeartbeats 1500000
variable {V C : Type*} {G : Network V} {B : Finset C} {S U : Finset V}
    {d q j p h : ℕ} {ℓ C₀ : ℝ}

namespace Codec99
variable (E : Codec99 B p) {s : G.State C} {z : V → Option (Fin p)}

theorem proper99 (hr : Reach G none (mask U (E.encode ∘ s.val)) (E.encode ∘ s.val) z) :
    ∀ x y, y ∈ G.nb x → E.lift s.val z x ≠ E.lift s.val z y := by
  intro x y hy he
  have heq : z x = z y :=
    (E.read s.val z x (hr.blank_eq x)).symm.trans ((congrArg E.encode he).trans
      (E.read s.val z y (hr.blank_eq y)))
  by_cases hx : z x = none
  · have hy' : z y = none := heq.symm.trans hx
    simp only [lift,hx,hy',Option.elim_none] at he
    exact s.property x y hy he
  exact (hr.valid (E.start s U)).proper x hx y hy heq.symm

variable [Fintype C]

theorem lift99 (hr : Reach G none (mask U (E.encode ∘ s.val)) (E.encode ∘ s.val) z) :
    ∃ a : G.State C, ReflTransGen (G.move U) s a ∧ a.val = E.lift s.val z := by
  induction hr with
  | refl =>
    exact ⟨s,.refl,funext fun _ => (E.same _ _ rfl).symm⟩
  | @tail v w hprev hstep ih =>
    have hw : Reach G none (mask U (E.encode ∘ s.val)) (E.encode ∘ s.val) w :=
      .tail hprev hstep
    let b : G.State C := ⟨E.lift s.val w,E.proper99 hw⟩
    obtain ⟨a,ha,hv⟩ := ih
    refine ⟨b,?_,rfl⟩
    obtain ⟨x,hx⟩ := hstep.2.2
    have hoff (y : V) (hy : y ≠ x) : a.val y = b.val y := by
      rw [hv]
      change E.lift s.val v y = E.lift s.val w y
      simp only [lift,hx y hy]
    by_cases hu : x ∈ U
    · exact ha.tail (ReachBB50.move hu hoff)
    have hfixed (u : V → Option (Fin p))
        (hh : Reach G none (mask U (E.encode ∘ s.val)) (E.encode ∘ s.val) u) :
        E.lift s.val u x = s.val x := by
      refine E.same _ _ ?_
      by_cases hn : u x = none
      · exact hn.trans ((hh.blank_eq x).mp hn).symm
      have h := (hh.valid (E.start s U)).allowed x hn
      rw [mask,ite_eq_right hu] at h
      exact mem_singleton.mp h
    have hab : a = b := by
      apply Subtype.ext
      funext y
      by_cases hy : y = x
      · subst y
        rw [hv]
        exact (hfixed v hprev).trans (hfixed w hw).symm
      exact hoff y hy
    exact hab ▸ ha

end Codec99
end PaperB.Clear97
#print axioms PaperB.Clear97.Codec99.proper99
#print axioms PaperB.Clear97.Codec99.lift99
