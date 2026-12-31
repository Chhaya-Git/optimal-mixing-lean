module
public import Boost93

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87

variable {V C : Type*} [Fintype C] [DecidableEq C]
    {c : V → C} {F : Finset V} {G : Network V} {ℓ a : ℝ}

/-- The low-count probability for all alternative colours after independent redraws. -/
def Lists.low (D : Lists c F) (G : Network V) (blank : C) (hl : 2 ≤ ℓ)
    (R : V → Finset V) (a : ℝ) (x : V) :=
  Coupon.run (Coupon.small (releaseRate*a/4*ℓ)) ((R x).toList.map (D.draw hl))
    (candidates G c blank (R x) x)

theorem Lists.low_tail (D : Lists c F) (blank : C) (hl : 2 ≤ ℓ)
    (R : V → Finset V) (x : V) (hr : R x ⊆ G.nb x)
    (hx : a*ℓ^2/2 ≤ (D.usable G blank (R x) x ℓ 2055).card) :
    D.low G blank hl R a x ≤ exp (-(releaseRate*a*ℓ/16)) := by
  have hl' : 0 < ℓ := by linarith
  have hp : 0 < releaseRate := by unfold releaseRate; positivity
  have hb := mul_le_mul_of_nonneg_left hx hp.le
  let m : ℝ := (D.usable G blank (R x) x ℓ 2055).card
  have ht : releaseRate*a/4*ℓ ≤ releaseRate*m/(2*ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    unfold m
    linarith only [hb]
  have hh (A : Finset C) : Coupon.small (releaseRate*a/4*ℓ) A ≤
      Coupon.small (releaseRate*m/(2*ℓ)) A := by
    unfold Coupon.small
    split_ifs <;> linarith
  refine (Coupon.runs_mono hh _ _).trans
    ((D.released_bounds blank hl hr 2055).2.trans (exp_le_exp.mpr ?_))
  change -releaseRate*m/(8*ℓ) ≤ _
  rw [div_le_iff₀ (by positivity)]
  unfold m
  linarith only [hb]

variable [Fintype V] [Nonempty V]

theorem Lists.large (D : Lists c F) (blank : C) (hl : 2 ≤ ℓ)
    (R : V → Finset V) (hr : ∀ x, R x ⊆ G.nb x)
    (h : UpperX50.Upper G ℓ 1024)
    (hm : ∀ i, ∑ y, D.weight y i ≤ 5*Fintype.card V*ℓ/exp ℓ)
    (ho : (∑ x, ((omitted G F (R x) x).card:ℝ)) ≤ Fintype.card V)
    (ha : 40000 ≤ a*ℓ^2)
    (hu : ((univ.filter fun x => (released G c F (required c blank) x:ℝ) <
      a*ℓ^2).card:ℝ) ≤ (Fintype.card V:ℝ)/10000) :
    ∃ E : Finset V, (E.card:ℝ) ≤ (Fintype.card V:ℝ)/5000 ∧
      ∀ x ∉ E, D.low G blank hl R a x ≤ exp (-(releaseRate*a*ℓ/16)) := by
  let u := fun x => (released G c F (required c blank) x:ℝ)
  let v := fun x => ((D.usable G blank (R x) x ℓ 2055).card:ℝ)
  let A := univ.filter fun x => u x < a*ℓ^2
  let B := univ.filter fun x => a*ℓ^2/2 ≤ u x-v x
  have hx (x : V) : v x ≤ u x := Nat.cast_le.mpr (D.usable_le blank x (hr x))
  have hB : (B.card:ℝ)*20000 ≤ (Fintype.card V:ℝ) + Fintype.card V := by
    rw [← nsmul_eq_mul,← sum_const]
    have hl' : 0 < ℓ := by linarith
    have hh : ∑ _ ∈ B, (20000:ℝ) ≤ ∑ x ∈ B, (u x - v x) := by
      apply sum_le_sum
      intro x hxb
      exact le_trans (by linarith only [ha] : 20000 ≤ a*ℓ^2/2) (mem_filter.mp hxb).2
    exact hh.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => sub_nonneg.mpr (hx x))).trans ((D.loss_sum blank R h hl' hm).trans
        (add_le_add (Nat.cast_le.mpr (card_le_univ F)) ho)))
  refine ⟨A ∪ B,?_,?_⟩
  · have hA : (A.card:ℝ) ≤ (Fintype.card V:ℝ)/10000 := hu
    apply (Nat.cast_le.mpr (card_union_le A B)).trans
    rw [Nat.cast_add]
    linarith only [hA,hB]
  · intro x he
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt,not_le] at he
    exact D.low_tail blank hl R x (hr x) (by change _ ≤ v x; linarith only [he.1,he.2])

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Lists.large
