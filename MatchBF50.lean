module
public import SlotsBF50

@[expose] public section

/-! Independent labels at the slots give independent edges. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace MatchBF50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ}

open SlotsBF50 DrawO50

def pairs (m : ℕ) (I : Type*) : (Fin m → I × I) ≃ (Slots m → I) where
  toFun w := fun x => if x.2 then (w x.1).2 else (w x.1).1
  invFun g := fun x => (g (x,false),g (x,true))
  left_inv _ := rfl
  right_inv g := by ext ⟨x,b⟩; cases b <;> rfl

def total (R : I → I → Prop) (p : I → ℝ) : ℝ :=
  ∑ i : I × I, if R i.1 i.2 then p i.1*p i.2 else 0

omit [Fintype I] in
lemma term (R : I → I → Prop) (p : I → ℝ) (w : Fin m → I × I) :
    (if allowed R (pairs m I w) then weight p (pairs m I w) else 0) =
      ∏ j : Fin m, if R (w j).1 (w j).2 then p (w j).1*p (w j).2 else 0 := by
  have hr : allowed R (pairs m I w) ↔ ∀ j, R (w j).1 (w j).2 := Iff.rfl
  by_cases h : allowed R (pairs m I w)
  · rw [ite_eq_left h,weight,Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => ?_
    rw [ite_eq_left ((hr.mp h) j),Fintype.prod_bool,mul_comm]
    rfl
  obtain ⟨j,hj⟩ := not_forall.mp (mt hr.mpr h)
  rw [ite_eq_right h,prod_eq_zero (mem_univ j) (ite_eq_right hj)]

theorem iid (R : I → I → Prop) (p : I → ℝ) (m : ℕ) :
    ∑ w : Slots m → I with allowed R w, weight p w = (total R p)^m := by
  rw [sum_filter,← Equiv.sum_comp (pairs m I)]
  simp only [term]
  have he := factor (fun _ : Fin m => fun i : I × I => if R i.1 i.2 then p i.1*p i.2 else 0)
  rw [prod_const,card_univ,Fintype.card_fin] at he
  unfold total
  convert he using 1
  refine sum_congr (by ext;simp) fun w _ => prod_congr rfl fun j _ => ?_
  by_cases h : R (w j).1 (w j).2 <;> simp [h]

theorem upper (R : I → I → Prop) (g : V → I) (h : Fintype.card V*d = 2*m)
    (hm : 0 < m) :
    prob (d:=d) (m:=m) (succeeds R g) ≤
      exp (budget I m) * (total R (empirical (freq g) (Fintype.card V)))^m := by
  have hd : 0 < d := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h; omega
  have he := SampleBE50.upper (g ∘ Prod.fst) (allowed R)
    (Fintype.equivOfCardEq (size h)) (by rw [slots]; omega)
  have hp : empirical (freq (g ∘ (Prod.fst : V × Fin d → V))) (Fintype.card (Slots m)) =
      empirical (freq g) (Fintype.card V) := by
    funext i
    rw [stubs,slots,← h,empirical,empirical,Nat.cast_mul,Nat.cast_mul]
    exact mul_div_mul_right _ _ (by positivity)
  rw [hp,slots] at he
  rw [prob,count h,events,← iid]
  refine he.trans_eq (congrArg (exp (budget I m) * ·) ?_)
  refine sum_congr ?_ fun _ _ => rfl
  ext
  simp

end MatchBF50
#print axioms MatchBF50.upper
