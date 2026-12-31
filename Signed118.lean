module
public import Sort118
public import Peak118

@[expose] public section

/-! A phase on each representative determines its value on
both orientations. Reversing the orientation inverts the phase. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {C : Type} [Fintype C] {N : C → Finset C}

def directed118 (N : C → Finset C) (t : reps118 N → ℂ) (a b : C) : ℂ :=
  ∏ e : reps118 N, ((if (a,b) = e.val then t e else 1) *
    (if (a,b) = e.val.swap then (t e)⁻¹ else 1))

theorem directed_at118 (t : reps118 N → ℂ) (e : reps118 N) :
    directed118 N t e.val.1 e.val.2 = t e := by
  have hn (f : reps118 N) : e.val ≠ f.val.swap := by
    intro he
    have he' : (e,false) = (f,true) := (label118 N).injective he
    exact Bool.false_ne_true (congrArg Prod.snd he')
  rw [directed118,prod_eq_single_of_mem e (mem_univ _)]
  · rw [ite_eq_left rfl,ite_eq_right (hn e),mul_one]
  intro f _ hf
  have he : e.val ≠ f.val := fun h => hf (Subtype.ext h.symm)
  rw [ite_eq_right he,ite_eq_right (hn f),one_mul]

theorem directed_neg118 {t : reps118 N → ℂ} (ht : ∀ e, ‖t e‖ = 1) (a b : C) :
    directed118 N t a b * directed118 N t b a = 1 := by
  rw [directed118,directed118,←prod_mul_distrib]
  refine prod_eq_one fun e _ => ?_
  have h : t e ≠ 0 := norm_ne_zero_iff.mp ((ht e).symm ▸ one_ne_zero)
  have ha : (b,a) = e.val.swap ↔ (a,b) = e.val := by
    exact Prod.swap_injective.eq_iff (a:=(a,b)) (b:=e.val)
  have hb : (b,a) = e.val ↔ (a,b) = e.val.swap := by
    simpa only [Prod.swap_swap,Prod.swap_prod_mk] using
      (Prod.swap_injective.eq_iff (a:=(a,b)) (b:=e.val.swap))
  simp only [ha,hb]
  split_ifs <;> simp [h]

theorem directed_norm118 {t : reps118 N → ℂ} (ht : ∀ e, ‖t e‖ = 1) (a b : C) :
    ‖directed118 N t a b‖ = 1 := by
  rw [directed118,norm_prod]
  refine prod_eq_one fun e _ => ?_
  split_ifs <;> simp [ht]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.directed_at118
#print axioms PaperB.Overlap107.directed_neg118
#print axioms PaperB.Overlap107.directed_norm118
