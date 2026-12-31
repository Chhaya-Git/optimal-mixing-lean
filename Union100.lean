module
public import Whole100

@[expose] public section

/-! Sum a bound over components by grouping admissible assignments by
their sets of reachable assignments. Components need not have equal size. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44

theorem Reach.symm {V C : Type*} {G : Network V} {blank : C} {A : V → Finset C}
    {s t : V → C} (h : Reach G blank A s t) (hs : Admissible G blank A s) :
    Reach G blank A t s := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h hstep ih =>
    obtain ⟨_,he,x,hx⟩ := hstep
    exact Relation.ReflTransGen.head
      ⟨Reach.valid h hs,fun y => (he y).symm,x,fun y hy => (hx y hy).symm⟩ ih

variable {V C : Type*} {G : Network V} {A : V → Finset (Option C)}

private def component100 (s : Whole100 G A) := Reach G none A s.val

private theorem component_eq100 (s t : Whole100 G A) :
    component100 t = component100 s ↔ Reach G none A s.val t.val := by
  constructor
  · intro he
    change component100 s t.val
    rw [← he]
    exact Relation.ReflTransGen.refl
  intro h
  funext z
  exact propext ⟨fun hz => h.trans hz,fun hz => (h.symm s.property.1).trans hz⟩

variable [Fintype V] [Fintype C]

private theorem component_sum100 (s : Whole100 G A) (f : (V → Option C) → ℝ) :
    ∑ t ∈ univ.filter (fun t : Whole100 G A => component100 t = component100 s), f t.val =
      ∑ t : Class G none A s.val, f t.val := by
  let promote (t : Class G none A s.val) : Whole100 G A :=
    ⟨t.val,t.property.valid s.property.1,
      fun x h => s.property.2 x ((t.property.blank_eq x).mp h)⟩
  refine sum_bij'
    (fun t ht => ⟨t.val,(component_eq100 s t).mp (mem_filter.mp ht).2⟩)
    (fun t _ => promote t) (fun _ _ => mem_univ _) ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact fun t _ => mem_filter.mpr ⟨mem_univ _,(component_eq100 s (promote t)).mpr t.property⟩

/-- If the same fraction bounds every component, it bounds the union.
The statement also covers an empty global state space. -/
theorem union100 (bad : (V → Option C) → Prop) (δ : ℝ)
    (hc : ∀ s : Whole100 G A, mass (fun t : Class G none A s.val => bad t.val) ≤
      δ * Fintype.card (Class G none A s.val)) :
    mass (fun t : Whole100 G A => bad t.val) ≤ δ * Fintype.card (Whole100 G A) := by
  let K := (univ : Finset (Whole100 G A)).image component100
  have hm : ∀ s ∈ (univ : Finset (Whole100 G A)), component100 s ∈ K :=
    fun s hs => mem_image_of_mem component100 hs
  change (∑ t : Whole100 G A, ind (bad t.val)) ≤ _
  rw [show δ * Fintype.card (Whole100 G A) = ∑ _t : Whole100 G A, δ by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]]
  rw [← sum_fiberwise_of_maps_to hm, ← sum_fiberwise_of_maps_to hm (fun _ => δ)]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨s,_,rfl⟩ := mem_image.mp hk
  rw [component_sum100 s (fun t => ind (bad t)), component_sum100 s (fun _ => δ),
    sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact hc s

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Reach.symm
#print axioms PaperB.Redraw93.union100
