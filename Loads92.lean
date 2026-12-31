module
public import Identification92

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Finset HolesT50

variable {V α : Type*} [Fintype V]

/-- Expected number of edges from a fixed test vertex to the indicated
colour class, when the test vertex has a different colour. -/
def mass (d : ℕ) (c : V → α) (F : Finset V) (i : α) : ℝ :=
  (bucket c F i).card * ((d:ℝ)/Fintype.card V)

theorem mass_nonneg (d : ℕ) (c : V → α) (F : Finset V) (i : α) :
    0 ≤ mass d c F i := by
  unfold mass
  positivity

theorem mass_le (d : ℕ) (c : V → α) (F : Finset V) (i : α) :
    mass d c F i ≤ mass d c univ i := by
  unfold mass
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

variable [Fintype α] [DecidableEq α]

omit [Fintype V] [Fintype α] in
private lemma bucket_eq (c : V → α) (F : Finset V) (i : α) :
    bucket c F i = F.filter (fun x => c x = i) := by
  ext x
  simp only [bucket, mem_filter]

private lemma sum_nonblank (d : ℕ) (c : V → α) (blank : α) (F : Finset V) :
    ∑ i ∈ univ.erase blank, mass d c F i =
      ((F.card:ℝ)-(bucket c F blank).card)*((d:ℝ)/Fintype.card V) := by
  have h : Set.MapsTo c ↑F ↑(univ : Finset α) := fun _ _ => mem_univ _
  have hs : ∑ i : α, (bucket c F i).card = F.card := by
    simpa only [bucket_eq] using (card_eq_sum_card_fiberwise h).symm
  have hs' : ∑ i : α, mass d c F i = F.card*((d:ℝ)/Fintype.card V) := by
    simp only [mass, ← sum_mul, ← Nat.cast_sum, hs]
  rw [sub_mul, eq_sub_iff_add_eq]
  rw [← sum_erase_add _ _ (mem_univ blank)] at hs'
  exact hs'

theorem sum_mass (d : ℕ) (c : V → α) (blank : α) (F : Finset V)
    (h : ∀ x ∈ F, c x ≠ blank) :
    ∑ i ∈ univ.erase blank, mass d c F i = F.card*((d:ℝ)/Fintype.card V) := by
  have h0 : bucket c F blank = ∅ := by
    rw [bucket_eq]
    apply eq_empty_of_forall_notMem
    intro x hx
    exact h x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  rw [sum_nonblank, h0, card_empty, Nat.cast_zero, sub_zero]

theorem sum_full_mass (d : ℕ) (c : V → α) (blank : α) :
    ∑ i ∈ univ.erase blank, mass d c univ i =
      ((Fintype.card V:ℝ)-(Penalty87.exterior c blank).card)*((d:ℝ)/Fintype.card V) := by
  rw [sum_nonblank, card_univ]
  rw [bucket_eq, Penalty87.exterior]

end PaperB.Tables92
#print axioms PaperB.Tables92.mass_nonneg
#print axioms PaperB.Tables92.mass_le
#print axioms PaperB.Tables92.sum_mass
#print axioms PaperB.Tables92.sum_full_mass
