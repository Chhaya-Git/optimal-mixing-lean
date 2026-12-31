module
public import Main134
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The first two cycle coordinates characterize the simple pairings.
A loop gives a one-vertex tour. Two distinct edges with the same ends
give a two-vertex tour with different incoming and outgoing ports. -/
noncomputable section
open scoped Classical Fin.CommRing
namespace PaperB.Overlap107
open Finset SlotsBF50 EdgeBL50
set_option maxHeartbeats 1600000

variable {V : Type} {d j : ℕ} {p : V × Fin d → V × Fin d}

private theorem exclude136 [Fintype V] (h : (cycles127 p j).card = 0) :
    ∀ x : tour127 V d j, ¬runs127 p x := by
  rw [cycles127,card_eq_zero,image_eq_empty,filter_eq_empty_iff] at h
  exact fun x => h (mem_univ x)

private theorem loopless136 (h : ∀ x : tour127 V d 0, ¬runs127 p x)
    (hp : ∀ u, p u ≠ u) (u : V × Fin d) : u.1 ≠ (p u).1 := by
  intro he
  let x : tour127 V d 0 := fun _ => (u.1,fun b => if b then u.2 else (p u).2)
  apply h x
  refine ⟨⟨fun i j _ => by omega, fun _ hu => hp u (Prod.ext he.symm hu)⟩,?_⟩
  intro i
  exact Prod.ext he.symm rfl

private theorem parallel136 (h : ∀ x : tour127 V d 1, ¬runs127 p x)
    (hp : Function.Involutive p) (hl : ∀ u, u.1 ≠ (p u).1)
    (u v : V × Fin d) (h₁ : u.1 = v.1) (h₂ : (p u).1 = (p v).1) : u = v := by
  by_contra huv
  let x : tour127 V d 1 := fun i => if i = 0 then
    (u.1,fun b => if b then u.2 else v.2)
    else ((p u).1,fun b => if b then (p v).2 else (p u).2)
  apply h x
  have hport : port127 x 0 false = v := Prod.ext h₁ rfl
  have hport' : port127 x 1 true = p v := Prod.ext h₂ rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hl u he).elim
    · exact (hl u he.symm).elim
    · rfl
  · intro i
    fin_cases i
    · exact fun hv => huv (Prod.ext h₁ hv.symm)
    · exact fun hv => huv (hp.injective (Prod.ext h₂ hv))
  · intro i
    fin_cases i
    · rfl
    · change p (port127 x 1 true) = port127 x 0 false
      rw [hport',hp,hport]

theorem simple136 (d n : ℕ) (hn : Even (n*d)) (σ : space125 d n) :
    simple125 d n σ ↔ counts127 d n σ 0 = 0 ∧ counts127 d n σ 1 = 0 := by
  refine ⟨fun h => ⟨no_loop127 d n σ h,no_double127 d n σ h⟩,?_⟩
  rintro ⟨h₀,h₁⟩
  rw [counts127,dite_eq_left hn] at h₀ h₁
  rw [simple125,dite_eq_left hn]
  let e := (deal125 hn).trans σ
  let p := mate115 (deal125 hn) σ
  have hm (s : Slots (n*d/2)) : p (e s) = e (mate s) :=
    mate_apply115 _ _ s.1 s.2
  have hl := loopless136 (exclude136 h₀) (mate_ne115 _ _)
  have hi (s t : Slots (n*d/2)) (he : source e s = source e t)
      (hf : source e (mate s) = source e (mate t)) : s = t := by
    apply e.injective
    refine parallel136 (exclude136 h₁) (mate_involutive115 _ _) hl _ _ he ?_
    change (p (e s)).1 = (p (e t)).1
    rw [hm,hm]
    exact hf
  constructor
  · intro i _ he
    apply hl (e (i,false))
    change (e (i,false)).1 = (p (e (i,false))).1
    rw [hm]
    exact he
  intro i _ j _ he
  rcases EdgeBL50.key_eq he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact congrArg Prod.fst (hi (i,false) (j,false) ha hb)
  exact congrArg Prod.fst (hi (i,false) (j,true) ha hb)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.simple136
