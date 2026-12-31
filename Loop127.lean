module
public import Tour127

@[expose] public section

/-! Simplicity excludes tours of lengths one and two. -/
noncomputable section
open scoped Classical Fin.CommRing
namespace PaperB.Overlap107
open Finset SlotsBF50 EdgeBL50
set_option maxHeartbeats 1500000

def counts127 (d n : ℕ) (σ : space125 d n) (j : ℕ) :=
  if h : Even (n*d) then (cycles127 (mate115 (deal125 h) σ) j).card else 0

private theorem no_runs127 {V : Type} [Fintype V] {d j : ℕ}
    {p : V × Fin d → V × Fin d} (h : ∀ x : tour127 V d j, ¬runs127 p x) :
    (cycles127 p j).card = 0 := by
  rw [cycles127,card_eq_zero,image_eq_empty,filter_eq_empty_iff]
  exact fun x _ => h x

theorem no_loop127 (d n : ℕ) (σ : space125 d n) (hs : simple125 d n σ) :
    counts127 d n σ 0 = 0 := by
  by_cases h : Even (n*d)
  · rw [simple125,dite_eq_left h] at hs
    rw [counts127,dite_eq_left h]
    apply no_runs127
    intro x hx
    let e := (deal125 h).trans σ
    let s := e.symm (port127 x 0 true)
    have he : source e s = (x 0).1 := congrArg Prod.fst (e.apply_symm_apply _)
    have hm : source e (mate s) = (x 0).1 := by
      have hr := hx.2 0
      rw [show (0 : Fin (0+1)) + 1 = 0 by decide] at hr
      exact congrArg Prod.fst hr
    exact EdgeBL50.different hs (t:=s) (mem_univ _) (he.trans hm.symm)
  rw [counts127,dite_eq_right h]

private theorem slot_eq127 {V : Type} [Fintype V] {m : ℕ} {w : Slots m → V}
    (hs : Simple w univ) {s t : Slots m} (he : w s = w t) (hm : w (mate s) = w (mate t)) :
    s = t := by
  have h : s.1 = t.1 := by
    apply hs.2 (mem_univ s.1) (mem_univ t.1)
    rw [← ends w s,← ends w t,he,hm]
  rcases s with ⟨i,u⟩
  rcases t with ⟨j,v⟩
  change i = j at h
  subst j
  cases u <;> cases v
  · rfl
  · exact (hs.1 i (mem_univ i) he).elim
  · exact (hs.1 i (mem_univ i) he.symm).elim
  · rfl

theorem no_double127 (d n : ℕ) (σ : space125 d n) (hs : simple125 d n σ) :
    counts127 d n σ 1 = 0 := by
  by_cases h : Even (n*d)
  · rw [simple125,dite_eq_left h] at hs
    rw [counts127,dite_eq_left h]
    apply no_runs127
    intro x hx
    let e := (deal125 h).trans σ
    let s := e.symm (port127 x 0 true)
    let t := e.symm (port127 x 0 false)
    have he : source e s = (x 0).1 := congrArg Prod.fst (e.apply_symm_apply _)
    have ht : source e t = (x 0).1 := congrArg Prod.fst (e.apply_symm_apply _)
    have hm : source e (mate s) = (x 1).1 := by
      have hr := hx.2 0
      rw [zero_add] at hr
      exact congrArg Prod.fst hr
    have hn : source e (mate t) = (x 1).1 := by
      have hr := hx.2 1
      rw [show (1 : Fin (1+1)) + 1 = 0 by decide] at hr
      have hf := congrArg (mate115 (deal125 h) σ) hr
      rw [mate_involutive115] at hf
      exact congrArg Prod.fst hf.symm
    have hst : s = t := slot_eq127 hs (he.trans ht.symm) (hm.trans hn.symm)
    have hport : port127 x 0 false = port127 x 0 true := e.symm.injective hst.symm
    exact hx.1.2 0 (congrArg Prod.snd hport)
  rw [counts127,dite_eq_right h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.no_loop127
#print axioms PaperB.Overlap107.no_double127
