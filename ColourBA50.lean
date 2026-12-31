module
public import FillBA50

@[expose] public section

/-! Construct a proper colouring by extending a partial colouring by one vertex at a time. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace ColourBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50

variable (H : Conditions G C d ℓ)
include H

lemma trial (h : PartialZ50.proper G S σ) (i : C) :
    Problem G S σ univ (fun _ => univ.erase i) d ℓ := by
  refine ⟨H,h,fun _ _ => mem_univ _,?_,?_⟩
  · have he : (S.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
    rw [shrink,card_univ]
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (Fintype.card C))]
  intro _ _
  have he : (univ : Finset C) \ univ.erase i = {i} := by ext; simp
  rw [he,card_singleton]
  exact Nat.le_floor (by push_cast; linarith [H.range.data.min])

lemma seed (x : V) : ((G.nb x).card:ℝ) ≤ Fintype.card V/(d:ℝ)^5 := by
  rw [H.degree x,le_div_iff₀ (pow_pos H.range.data.hd _),← pow_succ']
  exact H.range.size

variable [Nonempty C]

lemma extend (h : PartialZ50.proper G (S.erase x) σ) :
    ∃ τ : V → C, PartialZ50.proper G S τ := by
  let i : C := Classical.ofNonempty
  obtain ⟨τ,hτ,he,_⟩ := FillBA50.batch (trial H h i) (seed H x)
  refine ⟨_,PartialZ50.put (B:=univ) (i:=i) hτ (PartialZ50.mem.mpr ⟨mem_univ _,?_⟩)⟩
  exact fun y hy hw => (mem_erase.mp (he y (mem_inter.mpr ⟨hy,hw⟩))).1

theorem colour (S : Finset V) : ∃ τ : V → C, PartialZ50.proper G S τ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨σ,hσ⟩ := ih _ (erase_ssubset hx)
      exact extend H hσ
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨fun _ => Classical.ofNonempty,by simp [PartialZ50.proper]⟩

omit [Nonempty C] in
theorem nonempty : Nonempty (G.State C) := by
  let _ : Nonempty C := Fintype.card_pos_iff.mp H.range.colors
  obtain ⟨τ,hτ⟩ := colour H univ
  exact ⟨τ,fun _ _ he => hτ _ (mem_univ _) _ he (mem_univ _)⟩

end ColourBA50
#print axioms ColourBA50.nonempty
