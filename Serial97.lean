module
public import Clear97
public import Peel97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93
variable {V C : Type*} {G : Network V} {A : V → Finset C}
    {s t : V → C} {blank : C} {T : Finset V} {r : V → ℕ}
variable [DecidableEq C] {S D R : Finset V} {b : C} {k B : ℕ} {p : ℝ}

/-- Each site to be peeled from U has a sufficient supply of colours
avoided by all neighbours still in U. Any blockers are earlier sites. -/
def supply (G : Network V) (blank b : C) (A : V → Finset C)
    (s : V → C) (S D : Finset V) (k B : ℕ) (p : ℝ) :=
  ∀ U ⊆ D, ∀ x ∈ U, ((G.nb x ∩ U).card:ℝ) ≤ p/2 →
    ∃ M, suitable blank b A k x M ∧ (blockers G s x M).card ≤ B ∧
      blockers G s x M ⊆ S \ U

theorem serial97 (hs : supply G blank b A s S D k B p)
    (hd : ∀ U ⊆ D, U.Nonempty → ∃ x ∈ U, ((G.nb x ∩ U).card:ℝ) ≤ p/2)
    (hr : R ⊆ D) :
    ∃ (L : V → Finset C) (r : V → ℕ), ∀ x ∈ R,
      suitable blank b A k x (L x) ∧ (blockers G s x (L x)).card ≤ B ∧
      blockers G s x (L x) ⊆ S ∧
      ∀ y ∈ blockers G s x (L x), y ∈ R → r y < r x := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with he | hne
    · exact ⟨fun _ => ∅,fun _ => 0,fun x hx => False.elim (notMem_empty x (he ▸ hx))⟩
    obtain ⟨x,hx,hl⟩ := hd R hr hne
    obtain ⟨M,hm,hcount,hsub⟩ := hs R hr x hx hl
    obtain ⟨L,r,hh⟩ := ih (R.erase x) (erase_ssubset hx) ((erase_subset x R).trans hr)
    refine ⟨Function.update L x M,(fun y => if y = x then 0 else r y+1),?_⟩
    intro y hy
    by_cases he : y = x
    · subst y
      rw [Function.update_self]
      exact ⟨hm,hcount,(hsub.trans sdiff_subset),
        fun z hz hu => False.elim ((mem_sdiff.mp (hsub hz)).2 hu)⟩
    · rw [Function.update_of_ne he]
      obtain ⟨ha,hb,hc,ho⟩ := hh y (mem_erase.mpr ⟨he,hy⟩)
      refine ⟨ha,hb,hc,?_⟩
      intro z hz hu
      simp only [ite_eq_right he]
      by_cases hz' : z = x
      · rw [ite_eq_left hz']
        exact Nat.succ_pos _
      · rw [ite_eq_right hz']
        exact Nat.succ_lt_succ (ho z hz (mem_erase.mpr ⟨hz',hu⟩))

end PaperB.Clear97
#print axioms PaperB.Clear97.serial97
