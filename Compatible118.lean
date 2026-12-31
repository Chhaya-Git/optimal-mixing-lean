module
public import Prescribed118
public import Mass118
public import Orient118

@[expose] public section

/-! A compatible ordered port assignment consists of a word of unordered types of prescribed multiplicities and one orientation bit per pair. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  {R : A → A} {L : B × Bool ↪ A}

theorem compatible118 (e : J × Bool ≃ I) (hL : ∀ b u, R (L (b,u)) = L (b,!u))
    (f : I → A) (hs : ∀ i, f i ∈ Set.range L)
    (hr : ∀ b, hist115 f (L (b,true)) = hist115 f (L (b,false))) :
    (univ.filter fun y : I → A => table115 y = table115 f ∧ opp115 e R y).card =
      (univ.filter fun g : J → B => hist115 g = fun b => hist115 f (L (b,false))).card *
        2^Fintype.card J := by
  let G := univ.filter fun g : J → B => hist115 g = fun b => hist115 f (L (b,false))
  let F : (J → B) × (J → Bool) → I → A := fun p => orient118 e L p.1 p.2
  have he : (univ.filter fun y : I → A => table115 y = table115 f ∧ opp115 e R y) =
      (G ×ˢ univ).image F := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_image,mem_product,and_true,G]
    constructor
    · rintro ⟨hy,ho⟩
      have hm : ∀ i, y i ∈ Set.range L := by
        obtain ⟨σ,rfl⟩ := table_perm115 hy
        exact fun i => hs _
      obtain ⟨g,s,rfl⟩ := orient_exists118 e hL ho hm
      refine ⟨(g,s),?_,rfl⟩
      funext b
      rw [←orient_hist118 e L g s b false,(hist_table118 _ _).mpr hy]
    rintro ⟨⟨g,s⟩,hg,rfl⟩
    refine ⟨(hist_table118 _ _).mp ?_,orient_opp118 e hL _ _⟩
    change hist115 (orient118 e L g s) = hist115 f
    change hist115 g = _ at hg
    funext a
    by_cases h : a ∈ Set.range L
    · obtain ⟨⟨b,u⟩,rfl⟩ := h
      rw [orient_hist118,hg]
      cases u
      · rfl
      exact (hr b).symm
    rw [outside118 L f hs h]
    exact outside118 L _ (fun i => ⟨_,rfl⟩) h
  rw [he,card_image_of_injective _ (orient_inj118 e L),card_product,card_univ,
    Fintype.card_fun,Fintype.card_bool]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.compatible118
