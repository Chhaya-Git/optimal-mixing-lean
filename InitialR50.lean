module
public import SmallR50

@[expose] public section

/-! Transfer a uniform bound for the frozen set to the
unpinned short centres used by the network theorem. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace InitialR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

open OuterR50 WitnessR50 BoundsE50
variable {b : ℝ}

lemma count (P : Plan G C) (hP : P.pins.card ≤ M) (m : ℕ)
    (he : mass (P.brief m) ≤ b) :
    ((frozen P m).card:ℝ) ≤ b + M + 1 := by
  let X := univ.filter (P.brief m)
  have hs : frozen P m ⊆ insert P.mark (X ∪ P.pins) := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h|h|h
    · exact mem_insert_of_mem (mem_union_right _ h)
    · exact mem_insert.mpr (Or.inl h)
    by_cases hp : y ∈ P.pins
    · exact mem_insert_of_mem (mem_union_right _ hp)
    exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp,h⟩))
  have hu : (frozen P m).card ≤ X.card + M + 1 :=
    ((card_le_card hs).trans (card_insert_le _ _)).trans
      (Nat.add_le_add_right ((card_union_le X P.pins).trans (Nat.add_le_add_left hP _)) _)
  have hx : (X.card:ℝ) ≤ b := (mass_eq_card _).symm.le.trans he
  refine le_trans ?_ (add_le_add_left (add_le_add_left hx (M:ℝ)) 1)
  exact_mod_cast hu

theorem transfer (hs : Centred45.residual G d)
    (h : ¬Bad G C m d (b+M+1) H (z+5)) (P : Plan G C)
    (hP : P.pins.card ≤ M) (he : mass (P.brief m) ≤ b) :
    mass (BoundsE50.rare P m z) ≤ H*Fintype.card V := by
  refine le_trans (mass_mono (B:=low P m (z+5)) ?_) (le_of_not_gt ?_)
  · exact fun _ hv => ⟨mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr hv.1.2)⟩,hv.2⟩
  exact fun ht => h ⟨hs,P,count P hP m he,ht⟩

end InitialR50
#print axioms InitialR50.count
#print axioms InitialR50.transfer
