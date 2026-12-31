module
public import AssignBB50

@[expose] public section

/-! A target using at most four fifths of the palette on the free vertices is reachable from every colouring agreeing on the exterior. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace RouteBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
open StageBB50

variable (H : Conditions G C d ℓ) (hc : sparseClosed G.nb h Uᶜ) (hh : h+4 ≤ threshold ℓ)
include H hc hh

theorem stage (P : Stage U S A B s t) : ReflTransGen (G.move U) s t := by
  induction S using Finset.strongInductionOn generalizing A B s with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨S',A',B',b,hs,hr,hb⟩ := AssignBB50.step P H hc hh hn
      exact hr.trans (ih S' hs hb)
    have he : s = t := Subtype.ext (funext fun x => P.fixed x (fun hx => hn ⟨x,hx⟩))
    rw [he]

theorem route (ha : 5*A.card ≤ 4*Fintype.card C)
    (ht : ∀ x ∈ U, t.val x ∈ A) (hf : G.pin U s = G.pin U t) :
    ReflTransGen (G.move U) s t := by
  refine stage H hc hh (S:=U) (B:=univ) (A:=A)
    ⟨Subset.refl _,subset_univ _,?_,?_,fun _ _ => mem_univ _,ht,G.pin_eq.mp hf,
      fun _ hx hn => False.elim (hn hx)⟩
  · rw [card_univ]
    omega
  have hu : (U.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  rw [shrink,card_univ]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (Fintype.card C))]

theorem join (ha : 5*A.card ≤ 4*Fintype.card C)
    (ht : ∀ x ∈ U, t.val x ∈ A) (hs : G.pin U s = G.pin U t)
    (he : G.pin U s = G.pin U a) :
    ReflTransGen (G.move U) s a :=
  (route H hc hh ha ht hs).trans (ReachBB50.back (route H hc hh ha ht (he.symm.trans hs)))

end RouteBB50
#print axioms RouteBB50.route
#print axioms RouteBB50.join
