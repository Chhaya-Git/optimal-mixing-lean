module
public import Whole100
public import Pins50

@[expose] public section

/-! Restore the original colours at pins. During a marked experiment, the
source colour of the mark and every dummy coordinate are held fixed. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Independent44
set_option maxHeartbeats 1200000

variable {V C : Type*} [Fintype V] [Fintype C]

abbrev Space (G : Network V) (U : Finset V) (σ : G.State C) (x : V)
    (a : ↥(Pins50.lists G U σ x)) :=
  Moves49.Env (Pins50.free G U) (Pins50.lists G U σ) x a

variable {G : Network V} {U : Finset V} {σ : G.State C} {x : V}
    {a : ↥(Pins50.lists G U σ x)} {s t : Space G U σ x a}

def colour (s : Space G U σ x a) (y : V) : Option C :=
  some ((Pins50.restore G U σ (Moves49.src s)).val y)

def masks (s : Space G U σ x a) (y : V) : Finset (Option C) :=
  if y ∈ U ∧ y ≠ x then
    if y ∈ (Pins50.free G U).nb x then univ.erase (some a.val) else univ
  else {colour s y}

def fixed (s t : Space G U σ x a) : Prop :=
  ∀ y, ¬(y ∈ U ∧ y ≠ x) → s.val.val y = t.val.val y

theorem fixed.symm (h : fixed s t) : fixed t s := fun y hy => (h y hy).symm

theorem value (s : Space G U σ x a) (y : V) :
    colour s y = some (if y ∈ U then s.val.val y else σ.val y) := rfl

theorem nonblank (s : Space G U σ x a) (y : V) : colour s y ≠ none :=
  Option.some_ne_none _

theorem fixed.masks_eq (h : fixed s t) : masks s = masks t := by
  funext y
  by_cases hy : y ∈ U ∧ y ≠ x
  · simp [masks,hy]
  simp only [masks,ite_eq_right hy,value,h y hy]

theorem adm (s : Space G U σ x a) : Admissible G none (masks s) (colour s) := by
  constructor
  · intro y _ z hz he
    exact (Pins50.restore G U σ (Moves49.src s)).property y z hz
      (Option.some.inj he.symm)
  intro y _
  by_cases hy : y ∈ U ∧ y ≠ x
  · rw [masks,ite_eq_left hy]
    split
    · rename_i he
      have hv := s.property y
      rw [Moves49.mark,ite_eq_left he] at hv
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rw [value,ite_eq_left hy.1]
      exact fun h => (mem_erase.mp hv).1 (Option.some.inj h)
    exact mem_univ _
  rw [masks,ite_eq_right hy]
  exact mem_singleton_self _

theorem fixed_inj {r : Space G U σ x a} (hs : fixed r s) (ht : fixed r t)
    (h : colour s = colour t) : s = t := by
  apply Subtype.ext
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ U
  · have he := congrFun h y
    rw [value,value,ite_eq_left hy,ite_eq_left hy] at he
    exact Option.some.inj he
  exact (hs y (fun h => hy h.1)).symm.trans (ht y (fun h => hy h.1))

theorem fixed_surj (s : Space G U σ x a) (z : V → Option C)
    (hz : Admissible G none (masks s) z) (hb : ∀ y, z y ≠ none) :
    ∃ t : Space G U σ x a, fixed s t ∧ colour t = z := by
  let f := fun y => if y ∈ U then (z y).getD a.val else s.val.val y
  have hfree (y : V) (hy : y ∈ U) : some (f y) = z y := by
    rw [show f y = (z y).getD a.val from ite_eq_left hy]
    exact colour_get z a.val (hb y)
  have hpin (y : V) (hy : ¬(y ∈ U ∧ y ≠ x)) : z y = colour s y := by
    have h := hz.allowed y (hb y)
    rwa [masks,ite_eq_right hy,mem_singleton] at h
  have hof (y : V) (hy : y ∉ U) : z y = some (σ.val y) := by
    rw [hpin y (fun h => hy h.1),value,ite_eq_right hy]
  have hp : ∀ y, ∀ v ∈ (Pins50.free G U).nb y, f y ≠ f v := by
    intro y v hv he
    obtain ⟨hy,hu,hv'⟩ := (Pins50.edge G U _ _).mp hv
    exact hz.proper y (hb _) v hv' (by rw [← hfree y hy,← hfree v hu,he])
  have hl (y : V) : f y ∈ Pins50.lists G U σ y := by
    rw [Pins50.lists]
    split
    · rename_i hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro v hv hn he
      exact hz.proper y (hb _) v hv (by rw [← hfree y hy,hof v hn,he])
    exact mem_univ _
  have ha (y : V) : f y ∈ Moves49.mark (Pins50.free G U) (Pins50.lists G U σ) x a y := by
    rw [Moves49.mark]
    split
    · rename_i hv
      have hy := ((Pins50.edge G U _ _).mp hv).2.1
      have hn : y ≠ x := fun he => (Pins50.free G U).loopless x (he ▸ hv)
      have he := hz.allowed y (hb y)
      rw [masks,ite_eq_left (And.intro hy hn),ite_eq_left hv,mem_erase] at he
      exact mem_erase.mpr ⟨fun heq => he.1 (by rw [← hfree y hy,heq]),hl y⟩
    exact hl y
  let t : Space G U σ x a := ⟨⟨f,hp⟩,ha⟩
  refine ⟨t,?_,?_⟩
  · intro y hy
    change s.val.val y = f y
    by_cases hu : y ∈ U
    · have he := hpin y hy
      rw [← hfree y hu,value,ite_eq_left hu] at he
      exact (Option.some.inj he).symm
    exact (ite_eq_right hu).symm
  funext y
  rw [value]
  by_cases hy : y ∈ U
  · rw [ite_eq_left hy]
    exact hfree y hy
  rw [ite_eq_right hy,hof y hy]

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.adm
#print axioms PaperB.Redraw93.Signed101.fixed_inj
#print axioms PaperB.Redraw93.Signed101.fixed_surj
