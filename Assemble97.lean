module
public import Serial97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93
variable {V C : Type*} {G : Network V} {A : V → Finset C}
    {s t : V → C} {blank : C} {T : Finset V} {r : V → ℕ}
variable [DecidableEq C] {S D R : Finset V} {b : C} {k B : ℕ} {p : ℝ}

/-- Put sites with no blockers first, the simultaneous deletion second
and the sites in the serial deletion last. -/
theorem assemble (hlive : ∀ x ∈ S, s x ≠ blank) (hDS : D ⊆ S)
    (hfree : ∀ x ∈ S, x ∉ D → ∃ M, suitable blank b A k x M ∧ blockers G s x M = ∅)
    (hs : supply G blank b A s S D k B p)
    (hd : ∀ U ⊆ D, U.Nonempty → ∃ x ∈ U, ((G.nb x ∩ U).card:ℝ) ≤ p/2) :
    ∃ L r, Choices G blank b A s S D (remainder G p D) k B L r := by
  let R := remainder G p D
  have hRD : R ⊆ D := filter_subset _ _
  obtain ⟨F,f,hserial⟩ := serial97 hs hd hRD
  let order := fun x => if x ∈ R then f x + 2 else if x ∈ D then 1 else 0
  have options (x : V) : ∃ M : Finset C, x ∈ S →
      suitable blank b A k x M ∧
      (x ∉ D → blockers G s x M = ∅) ∧
      (x ∈ D → (blockers G s x M).card ≤ B) ∧
      (x ∈ D \ R → blockers G s x M ⊆ S \ D) ∧
      ∀ y ∈ blockers G s x M, y ∈ S ∧ order y < order x := by
    by_cases hx : x ∈ S
    · by_cases hd' : x ∈ D
      · by_cases hr : x ∈ R
        · obtain ⟨ha,hb,hc,he⟩ := hserial x hr
          refine ⟨F x,fun _ => ⟨ha,fun hn => False.elim (hn hd'),fun _ => hb,
            fun h => False.elim ((mem_sdiff.mp h).2 hr),?_⟩⟩
          intro y hy
          refine ⟨hc hy,?_⟩
          by_cases hR : y ∈ R
          · simp only [order,ite_eq_left hr,ite_eq_left hR]
            exact Nat.add_lt_add_right (he y hy hR) _
          · simp only [order,ite_eq_left hr,ite_eq_right hR]
            split <;> omega
        · have hdeg : ((G.nb x ∩ D).card:ℝ) ≤ p/2 := by
            exact le_of_not_gt fun h => hr (mem_filter.mpr ⟨hd',h⟩)
          obtain ⟨M,ha,hb,hc⟩ := hs D (Subset.refl D) x hd' hdeg
          refine ⟨M,fun _ => ⟨ha,fun hn => False.elim (hn hd'),fun _ => hb,fun _ => hc,?_⟩⟩
          intro y hy
          obtain ⟨hS,hD⟩ := mem_sdiff.mp (hc hy)
          have hR : y ∉ R := fun he => hD (hRD he)
          exact ⟨hS,by simp [order,hr,hd',hR,hD]⟩
      · obtain ⟨M,ha,hb⟩ := hfree x hx hd'
        refine ⟨M,fun _ => ⟨ha,fun _ => hb,fun he => False.elim (hd' he),
          fun he => False.elim (hd' (mem_sdiff.mp he).1),?_⟩⟩
        simp [hb]
    · exact ⟨∅,fun h => False.elim (hx h)⟩
  choose L hL using options
  exact ⟨L,order,hlive,hRD,hDS,fun x hx => (hL x hx).1,
    fun x hx => (hL x hx).2.1,fun x hx => (hL x (hDS hx)).2.2.1 hx,
    fun x hx => (hL x (hDS (mem_sdiff.mp hx).1)).2.2.2.1 hx,
    fun x hx => (hL x hx).2.2.2.2⟩

end PaperB.Clear97
#print axioms PaperB.Clear97.assemble
