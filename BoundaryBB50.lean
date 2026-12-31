module
public import DegreeBB50

@[expose] public section

/-! A small set of extra colours suffices on vertices incident to the prescriptions. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace BoundaryBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
def boundary (G : Network V) (U : Finset V) := U ∩ Uᶜ.biUnion G.nb

lemma on_boundary (hx : x ∈ U) (hy : y ∈ G.nb x) (hu : y ∉ U) :
    x ∈ boundary G U := mem_inter.mpr ⟨hx,mem_biUnion.mpr
      ⟨y,mem_compl.mpr hu,(G.sym _ _).mp hy⟩⟩

lemma size (H : Conditions G C d ℓ)
    (hs : (Uᶜ.card:ℝ) ≤ Fintype.card V * DensityM50.fraction d ℓ) :
    ((boundary G U).card:ℝ) ≤ Fintype.card V/ℓ^13 := by
  have hp := H.range.data.hℓ
  have hd := H.range.data.hd
  have ht : (boundary G U).card ≤ Uᶜ.card*d := by
    refine (card_le_card inter_subset_right).trans (card_biUnion_le.trans ?_)
    simp only [H.degree,sum_const,smul_eq_mul]
    exact le_rfl
  have he : ((boundary G U).card:ℝ) ≤ Uᶜ.card*(d:ℝ) := by exact_mod_cast ht
  refine he.trans ((mul_le_mul_of_nonneg_right hs hd.le).trans_eq ?_)
  unfold DensityM50.fraction
  field_simp

omit [Fintype V] in
lemma enlarge (ha : 4*A.card ≤ 3*Fintype.card C) :
    ∃ B : Finset C, A ⊆ B ∧ 5*B.card ≤ 4*Fintype.card C ∧
      Fintype.card C ≤ 20*(B \ A).card+20 := by
  obtain ⟨B,hb,_,he⟩ := exists_subsuperset_card_eq (subset_univ A)
    (show A.card ≤ 4*Fintype.card C/5 by omega) (by rw [card_univ];omega)
  exact ⟨B,hb,by omega,by rw [card_sdiff_of_subset hb]; omega⟩

lemma greedy (H : Conditions G C d ℓ) (hc : sparseClosed G.nb h Uᶜ)
    (hh : h+4 ≤ threshold ℓ)
    (hs : (Uᶜ.card:ℝ) ≤ Fintype.card V * DensityM50.fraction d ℓ)
    (he : Fintype.card C ≤ 20*(B \ A).card+20) (s : G.State C) :
    ∃ σ : V → C, PartialZ50.proper G (boundary G U) σ ∧
      ∀ x ∈ boundary G U, σ x ∈ legal G Uᶜ s.val (B \ A) x := by
  let _ : Nonempty C := Fintype.card_pos_iff.mp H.range.colors
  apply PartialZ50.greedy
  intro T hT hn
  have ht := (Nat.cast_le.mpr (card_le_card hT)).trans (size H hs)
  obtain ⟨x,hx,hd⟩ := DegreeBB50.vertex H ht hn
  refine ⟨x,hx,(Nat.cast_lt (α:=ℝ)).mp ?_⟩
  have hu := hc x (notMem_compl.mpr (mem_inter.mp (hT hx)).1)
  have hw : Fintype.card C ≤ 20*((legal G Uᶜ s.val (B \ A) x).card + threshold ℓ)+20 := by
    have := PartialZ50.card G Uᶜ s.val (B \ A) x
    omega
  have hv : (Fintype.card C:ℝ) ≤ 20*((legal G Uᶜ s.val (B \ A) x).card + (threshold ℓ:ℝ))+20 :=
    by exact_mod_cast hw
  linarith only [hd,hv,H.range.large,H.range.data.hl,HypBA50.sub_card H.range]

end BoundaryBB50
#print axioms BoundaryBB50.greedy
