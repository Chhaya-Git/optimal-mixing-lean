module
public import Score97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87 PlanE50
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s : V → Option C} {G : Network V} {A : V → Finset (Option C)}
    {Z : Finset V} {m u : ℝ} {x y w : V} {k : ℕ} {o : C}

theorem low_marked (h : u ≤ m) :
    (tested s none Z).filter (low G none A Z m u s) ⊆ marked G none A Z m s := by
  intro x hx
  obtain ⟨hx,hs,_⟩ := mem_filter.mp hx
  exact mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,lt_of_lt_of_le hs h⟩)

/-- Transfer the exposure estimate to the actual uniform redraw.
The only possible loss comes from centres on triangles. -/
theorem controlled_low {a : ℝ}
    (hp : Masked96.Controlled G C k (Fintype.card V/200) (a/2) (2*u))
    (ht : mass (RegularB50.triangle G) ≤ a/2*Fintype.card V)
    (ha : 0 ≤ a) (hm : 2 ≤ m) (hu : u ≤ m) (hk : k = ⌈m⌉₊)
    (hroom : k ≤ Fintype.card C)
    (hs : Admissible G none A s) (hA : ∀ y ∉ Z, A y = univ)
    (hsize : ((marked G none A Z m s).card:ℝ) ≤ Fintype.card V/200) :
    (((tested s none Z).filter (low G none A Z m u s)).card:ℝ) ≤ a*Fintype.card V := by
  let U := (tested s none Z).filter (low G none A Z m u s)
  by_cases he : U.Nonempty
  · obtain ⟨w,hw⟩ := he
    have hn : s w ≠ none := mem_active.mp (mem_sdiff.mp (mem_filter.mp hw).1).1
    obtain ⟨o,_⟩ := Option.ne_none_iff_exists'.mp hn
    let h : Transport G A s Z m k w :=
      ⟨hs,hA,low_marked hu hw,hm,hk,hroom⟩
    let L := univ.filter (WitnessR50.low (h.plan o) k (2*u))
    let T := univ.filter (RegularB50.triangle G)
    have hfr : ((OuterR50.frozen (h.plan o) k).card:ℝ) ≤ Fintype.card V/200 := by
      rw [h.frozen]
      exact hsize
    have hl : mass (WitnessR50.low (h.plan o) k (2*u)) ≤ a/2*Fintype.card V :=
      hp (active s none) (h.plan o) rfl hfr
    have hsub : U ⊆ L ∪ T := by
      intro x hx
      by_cases htri : RegularB50.triangle G x
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,htri⟩)
      have hmark := low_marked hu hx
      obtain ⟨hy,_,hmean⟩ := mem_filter.mp hx
      obtain ⟨hact,hout⟩ := mem_sdiff.mp hy
      have hscore := h.score_eq (o:=o) (mem_active.mp hact) hout (not_not.mp htri)
      apply mem_union_left
      refine mem_filter.mpr ⟨mem_univ _,?_,hscore.trans_lt hmean⟩
      rwa [h.frozen]
    rw [mass_eq_card] at hl ht
    refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le L T))).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add hl ht).trans_eq (by ring)
  · change (U.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    exact mul_nonneg ha (Nat.cast_nonneg _)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.low_marked
#print axioms PaperB.Redraw93.controlled_low
