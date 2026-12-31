module
public import Main97

@[expose] public section

open scoped Classical
namespace PaperB.Clear97
open Finset

/-- Include all exceptional sites R at the outset. Their arrows enter
at most one further layer of sites with outgoing arrows. No assumption
on cycles among the exceptional sites is needed for this bound. -/
theorem closure97 {V : Type*} (I D R S : Finset V) (arrows : V → Finset V)
    {b : ℕ} (hr : R ⊆ D) (hd : D ⊆ S) (hi : I ⊆ S)
    (hs : ∀ x ∈ S, arrows x ⊆ S)
    (hoff : ∀ x ∈ S, x ∉ D → arrows x = ∅)
    (hout : ∀ x ∈ D \ R, arrows x ⊆ S \ D)
    (hb : ∀ x ∈ D, (arrows x).card ≤ b) :
    ∃ T : Finset V, I ⊆ T ∧ T ⊆ S ∧ (∀ x ∈ T, arrows x ⊆ T) ∧
      (T \ I).card ≤ b*(I ∩ D).card + (1+b)^2*R.card := by
  let A := R.biUnion arrows
  let B := (I ∪ A) ∩ (D \ R)
  let C := B.biUnion arrows
  let T := I ∪ (R ∪ A ∪ C)
  have hA : A ⊆ S := by
    intro y hy
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hy
    exact hs x (hd (hr hx)) he
  have hC : C ⊆ S \ D := by
    intro y hy
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hy
    exact hout x (mem_inter.mp hx).2 he
  have hT : T ⊆ S := union_subset hi (union_subset
    (union_subset (hr.trans hd) hA) (fun _ h => (mem_sdiff.mp (hC h)).1))
  refine ⟨T, subset_union_left, hT, ?_, ?_⟩
  · intro x hx
    by_cases hxd : x ∈ D
    · by_cases hxr : x ∈ R
      · intro y hy
        exact mem_union_right _ (mem_union_left _
          (mem_union_right _ (mem_biUnion.mpr ⟨x,hxr,hy⟩)))
      have hxa : x ∈ I ∪ A := by
        rcases mem_union.mp hx with h | h
        · exact mem_union_left _ h
        rcases mem_union.mp h with h | h
        · exact mem_union_right _ ((mem_union.mp h).resolve_left hxr)
        exact ((mem_sdiff.mp (hC h)).2 hxd).elim
      have hxb : x ∈ B := mem_inter.mpr ⟨hxa,mem_sdiff.mpr ⟨hxd,hxr⟩⟩
      exact fun y hy => mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨x,hxb,hy⟩))
    · rw [hoff x (hT hx) hxd]
      exact empty_subset _
  · have hcount (U : Finset V) (hu : U ⊆ D) : (U.biUnion arrows).card ≤ b*U.card := by
      refine (card_biUnion_le (s:=U) (t:=arrows)).trans ?_
      refine (sum_le_sum (fun x hx => hb x (hu hx))).trans_eq ?_
      rw [sum_const, smul_eq_mul, mul_comm]
    have ha : A.card ≤ b*R.card := hcount R hr
    have hsub : B ⊆ (I ∩ D) ∪ A := by
      intro x hx
      obtain ⟨hx,hxr⟩ := mem_inter.mp hx
      exact (mem_union.mp hx).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨h,(mem_sdiff.mp hxr).1⟩))
        (fun h => mem_union_right _ h)
    have hB : B.card ≤ (I ∩ D).card + b*R.card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ha _))
    have hc : C.card ≤ b*((I ∩ D).card + b*R.card) :=
      (hcount B (fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).1)).trans
        (Nat.mul_le_mul_left b hB)
    have hsub' : T \ I ⊆ R ∪ A ∪ C := fun _ h =>
      (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
    calc
      _ ≤ (R ∪ A ∪ C).card := card_le_card hsub'
      _ ≤ R.card + A.card + C.card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ R.card + b*R.card + b*((I ∩ D).card + b*R.card) :=
        Nat.add_le_add (Nat.add_le_add_left ha _) hc
      _ ≤ R.card + b*R.card + b*((I ∩ D).card + b*R.card) + b*R.card :=
        Nat.le_add_right _ _
      _ = _ := by ring

end PaperB.Clear97

#print axioms PaperB.Clear97.closure97
