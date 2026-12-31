module
public import Whole100
public import Free45

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset

variable {V C : Type*} [Fintype C]

/-- A singleton at each pin, a single ban at each processed neighbour,
and the full palette elsewhere. The no-blank condition is separate. -/
def masks100 (W : Finset V) (x : V) (t : V → C) (Y : Finset V) (v : V) :
    Finset (Option C) :=
  if v ∈ W.erase x then {some (t v)} else
    if v ∈ Y then Finset.univ.erase (some (t x)) else Finset.univ

variable [Fintype V] (G : Network V) (W : Finset V) (x : V)
    (i : G.State C) (Y : Finset V) (hY : Y ⊆ G.nb x \ W)

omit [Fintype V] in
private theorem unpinned100 {v : V} (hv : v ∉ W.erase x) (a : C) :
    some a ∈ masks100 W x i.val Y v ↔ (v ∈ Y → a ≠ i.val x) := by
  by_cases hy : v ∈ Y <;> simp [masks100,hv,hy]

include hY in
private theorem banned_iff100 (s : G.State C) :
    s ∈ G.banned W x i Y ↔ ∀ y, some (s.val y) ∈ masks100 W x i.val Y y := by
  simp only [Network.banned,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hp,hb⟩ y
    by_cases hy : y ∈ W.erase x
    · simp [masks100,hy,hp y hy]
    exact (unpinned100 G W x i Y hy _).mpr (hb y)
  intro ha
  constructor
  · intro y hy
    simpa [masks100,hy] using ha y
  intro y hy
  have h : y ∉ W.erase x := fun hw => (mem_sdiff.mp (hY hy)).2 (mem_of_mem_erase hw)
  exact (unpinned100 G W x i Y h _).mp (ha y) hy

/-- Uniform banned colourings correspond bijectively to masked
assignments without blanks. -/
def bans100 : ↥(G.banned W x i Y) ≃ Whole100 G (masks100 W x i.val Y) where
  toFun a := ⟨some ∘ a.val.val, ⟨fun y _ z hz he =>
    a.val.property y z hz (Option.some.inj he.symm),
    fun y _ => (banned_iff100 G W x i Y hY a.val).mp a.property y⟩,
    fun _ => Option.some_ne_none _⟩
  invFun z := by
    let t : G.State C := ⟨fun y => (z.val y).getD (i.val x), by
      intro y w hw he
      exact z.property.1.proper y (z.property.2 y) w hw
        ((colour_get z.val (i.val x) (z.property.2 w)).symm.trans
          ((congrArg some he.symm).trans (colour_get z.val (i.val x) (z.property.2 y))))⟩
    refine ⟨t,(banned_iff100 G W x i Y hY t).mpr ?_⟩
    intro y
    rw [show some (t.val y) = z.val y from colour_get z.val (i.val x) (z.property.2 y)]
    exact z.property.1.allowed y (z.property.2 y)
  left_inv _ := by rfl
  right_inv z := by exact Subtype.ext (funext fun y => colour_get z.val (i.val x) (z.property.2 y))

theorem bans_val100 (a : ↥(G.banned W x i Y)) :
    (bans100 G W x i Y hY a).val = some ∘ a.val.val := rfl

/-- In the cut graph, colours forbidden by a pinned neighbour are
already absent from the list. The mask representation keeps those
neighbours and removes their colours by ordinary properness. -/
theorem list100 (s : Independent44.LState (Free45.cut G (W.erase x))
    (Free45.lists G W x i Y)) (v : V) (hv : v ∉ W.erase x) :
    (Independent44.act (Free45.lists G W x i Y) s v).card =
      size G none (masks100 W x i.val Y)
        (bans100 G W x i Y hY ((Free45.split G W x i Y hY s).1)).val v := by
  let z := bans100 G W x i Y hY ((Free45.split G W x i Y hY s).1)
  have val (y : V) :
      z.val y = some (if y ∈ W.erase x then i.val y else s.val.val y) := rfl
  have mem (a : C) :
      a ∈ Independent44.act (Free45.lists G W x i Y) s v ↔
      some a ∈ (actual G none (masks100 W x i.val Y) z.val).legal v := by
    rw [Independent44.act,mem_filter,Free45.mem_lists hv,
      z.property.1.list (z.property.2 v),unpinned100 G W x i Y hv]
    constructor
    · rintro ⟨⟨hpin,hban⟩,hfree⟩
      refine ⟨hban,Option.some_ne_none _,?_⟩
      intro y hy he
      rw [val] at he
      have his := Option.some.inj he
      by_cases hw : y ∈ W.erase x
      · rw [ite_eq_left hw] at his
        exact hpin y hy hw his.symm
      rw [ite_eq_right hw] at his
      exact hfree y ((Free45.mem_cut G).mpr ⟨hv,hw,hy⟩) his.symm
    rintro ⟨hban,_,havoid⟩
    refine ⟨⟨?_,hban⟩,?_⟩
    · intro y hy hw he
      apply havoid y hy
      rw [val,ite_eq_left hw,he]
    intro y hy he
    obtain ⟨_,hw,hy⟩ := (Free45.mem_cut G).mp hy
    apply havoid y hy
    rw [val,ite_eq_right hw,he]
  have he : (Independent44.act (Free45.lists G W x i Y) s v).image some =
      (actual G none (masks100 W x i.val Y) z.val).legal v := by
    ext a
    cases a with
    | none => simp [z.property.1.list (z.property.2 v)]
    | some a => simp [mem]
  change _ = size G none (masks100 W x i.val Y) z.val v
  rw [← actual_size,← he,card_image_of_injective _ (fun _ _ h => Option.some.inj h)]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.masks100
#print axioms PaperB.Redraw93.bans100
#print axioms PaperB.Redraw93.bans_val100
#print axioms PaperB.Redraw93.list100
