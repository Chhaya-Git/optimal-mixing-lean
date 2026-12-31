module
public import Main97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93
variable {V C : Type*} {G : Network V} {A : V → Finset C}
    {s t : V → C} {blank : C} {T : Finset V} {r : V → ℕ}

/-- Replace the colours on the given set, leaving every other site alone. -/
def patch (s t : V → C) (T : Finset V) (x : V) := if x ∈ T then t x else s x

/-- Conditions for executing an assignment in increasing rank. Every
neighbour whose old colour conflicts must be included at lower rank. -/
structure Order (G : Network V) (blank : C) (A : V → Finset C)
    (s t : V → C) (T : Finset V) (r : V → ℕ) : Prop where
  active : ∀ x ∈ T, s x ≠ blank
  live : ∀ x ∈ T, t x ≠ blank
  allowed : ∀ x ∈ T, t x ∈ A x
  proper : ∀ x ∈ T, ∀ y ∈ G.nb x, y ∈ T → t y ≠ t x
  earlier : ∀ x ∈ T, ∀ y ∈ G.nb x, s y = t x → y ∈ T ∧ r y < r x

theorem Order.ext (h : Order G blank A s t T r) (y : V) :
    patch s t T y = blank ↔ s y = blank := by
  by_cases hy : y ∈ T
  · exact iff_of_false (by rw [patch,ite_eq_left hy]; exact h.live y hy) (h.active y hy)
  · rw [patch,ite_eq_right hy]

theorem Order.valid (h : Order G blank A s t T r) (hs : Admissible G blank A s) :
    Admissible G blank A (patch s t T) := by
  have new (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ G.nb x) :
      patch s t T y ≠ patch s t T x := by
    rw [patch,patch,ite_eq_left hx]
    by_cases he : y ∈ T
    · rw [ite_eq_left he]
      exact h.proper x hx y hy he
    · rw [ite_eq_right he]
      exact fun ha => he (h.earlier x hx y hy ha).1
  constructor
  · intro x hn y hy
    by_cases hx : x ∈ T
    · exact new x hx y hy
    by_cases he : y ∈ T
    · exact (new y he x ((G.sym x y).mp hy)).symm
    rw [patch,patch,ite_eq_right he,ite_eq_right hx]
    exact hs.proper x (mt (h.ext x).mpr hn) y hy
  · intro x hn
    by_cases hx : x ∈ T
    · rw [patch,ite_eq_left hx]
      exact h.allowed x hx
    · rw [patch,ite_eq_right hx]
      exact hs.allowed x (mt (h.ext x).mpr hn)

theorem Order.drop (h : Order G blank A s t T r) {x : V}
    (hm : ∀ y ∈ T, r y ≤ r x) : Order G blank A s t (T.erase x) r := by
  refine ⟨fun y hy => h.active y (mem_of_mem_erase hy),
    fun y hy => h.live y (mem_of_mem_erase hy),
    fun y hy => h.allowed y (mem_of_mem_erase hy),
    fun y hy z hz he => h.proper y (mem_of_mem_erase hy) z hz (mem_of_mem_erase he),?_⟩
  intro y hy z hz he
  have hy' := mem_of_mem_erase hy
  obtain ⟨hin,hr⟩ := h.earlier y hy' z hz he
  have hn : z ≠ x := fun hzx => (hr.trans_le (hm y hy')).ne (congrArg r hzx)
  exact ⟨mem_erase.mpr ⟨hn,hin⟩,hr⟩

theorem Order.path (h : Order G blank A s t T r) (hs : Admissible G blank A s) :
    Reach G blank A s (patch s t T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he|hne
    · rw [he,show patch s t ∅ = s by ext x; simp [patch]]
      exact Relation.ReflTransGen.refl
    obtain ⟨x,hx,hm⟩ := exists_max_image T r hne
    have h' := h.drop hm
    have prev := ih (T.erase x) (erase_ssubset hx) h'
    refine Relation.ReflTransGen.tail prev ⟨h.valid hs,fun y => (h.ext y).trans
      (h'.ext y).symm,x,?_⟩
    intro y hy
    simp [patch,hy]

end PaperB.Clear97
#print axioms PaperB.Clear97.Order.valid
#print axioms PaperB.Clear97.Order.path
