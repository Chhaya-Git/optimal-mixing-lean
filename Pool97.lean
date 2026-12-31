module
public import Supply97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93
variable {V C : Type*} {G : Network V} {A : V → Finset C}
    {s t : V → C} {blank : C} {T : Finset V} {r : V → ℕ}
variable [DecidableEq C] {S D R : Finset V} {b : C} {k B : ℕ} {p : ℝ}

/-- A pool allowed by all permanent bans can be used at every stage
of the peeling. At most p/2 names are lost to neighbours still in U. -/
theorem supply_of_pool {h cap : ℕ}
    (hd : ∀ x ∈ D, (G.nb x).card ≤ h*cap)
    (hp : ∀ x ∈ D, ∃ M : Finset C,
      ((k:ℝ)+h)+p/2 ≤ M.card ∧ M ⊆ A x ∧ blank ∉ M ∧ b ∉ M ∧
      blockers G s x M ⊆ S) :
    supply G blank b A s S D k (k*cap) p := by
  intro U hU x hx hdeg
  obtain ⟨M,hM,hA,hb,hi,hS⟩ := hp x (hU hx)
  let bad := (G.nb x ∩ U).image s
  have hcard : (bad.card:ℝ) ≤ p/2 := (Nat.cast_le.mpr card_image_le).trans hdeg
  have hsize : k+h+bad.card ≤ M.card := by
    exact_mod_cast (by linarith only [hcard,hM] :
      (k:ℝ)+h+bad.card ≤ M.card)
  have hroom : k+h ≤ (M \ bad).card := (Nat.le_sub_of_add_le hsize).trans (le_card_sdiff _ _)
  obtain ⟨L,hL,hk,hc⟩ := cheap G s x _ (hd x (hU hx)) hroom
  have hsub : L ⊆ M := hL.trans sdiff_subset
  refine ⟨L,⟨hk,hsub.trans hA,fun he => hb (hsub he),fun he => hi (hsub he)⟩,hc,?_⟩
  intro y hy
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  exact mem_sdiff.mpr ⟨hS (mem_filter.mpr ⟨hy',hsub he⟩),fun hh =>
    (mem_sdiff.mp (hL he)).2 (mem_image_of_mem s (mem_inter.mpr ⟨hy',hh⟩))⟩

variable [Fintype V] [Fintype C]

/-- Sites with a long list can use any currently legal alternative
apart from b. The current colour is removed before choosing. -/
theorem supply_free (hs : Admissible G blank A s)
    {x : V} (hx : s x ≠ blank) (hl : k+2 ≤ size G blank A s x) (b : C) :
    ∃ M, suitable blank b A k x M ∧ blockers G s x M = ∅ := by
  let L := (actual G blank A s).legal x
  let M := (L.erase (s x)).erase b
  have hsub : M ⊆ L := (erase_subset _ _).trans (erase_subset _ _)
  have hlegal (i : C) (hi : i ∈ M) := (hs.list hx i).mp (hsub hi)
  have hsize : k ≤ M.card := by
    rw [← actual_size] at hl
    change k+2 ≤ L.card at hl
    have drop (F : Finset C) (i : C) : F.card ≤ (F.erase i).card + 1 := by
      by_cases he : i ∈ F
      · exact (card_erase_add_one he).ge
      · rw [erase_eq_of_notMem he]
        omega
    have h' := drop L (s x)
    have h'' := drop (L.erase (s x)) b
    unfold M
    omega
  refine ⟨M,⟨hsize,fun i hi => (hlegal i hi).1,
    fun he => (hlegal blank he).2.1 rfl,notMem_erase _ _⟩,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  exact (hlegal _ he).2.2 y hy' rfl

end PaperB.Clear97
#print axioms PaperB.Clear97.supply_of_pool
#print axioms PaperB.Clear97.supply_free
