module
public import Free45
public import Shape45
public import Frame45
public import OneSite44

@[expose] public section

/-! # Inheriting the local frame under pinnings

The bound on edges in a ball of radius two is hereditary even under
arbitrary edge deletions. For every vertex lost from the ball, both
orientations of its original tree edge disappear from the induced ball.
This pays exactly for the drop in the allowed edge count. No further
condition on induced subsets is needed.
-/
noncomputable section
open scoped Classical
open Finset PaperB Shape45 Frame45 Flags.Secant.Adaptive
namespace Inherit45
variable {V : Type*} {G H : Network V}

lemma ball_mono (h : ∀ y, H.nb y ⊆ G.nb y) (g : V) :
    ball H g ⊆ ball G g := by
  intro v hv
  obtain ⟨hne, hv⟩ := mem_erase.mp hv
  refine mem_erase.mpr ⟨hne, ?_⟩
  rcases mem_union.mp hv with h₁|h₂
  · exact mem_union_left _ (h g h₁)
  · obtain ⟨j,hj,hv⟩ := mem_biUnion.mp h₂
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,h g hj,h j hv⟩)

lemma edges_mono (h : ∀ y, H.nb y ⊆ G.nb y) (g : V) :
    edges H g ⊆ edges G g := by
  have hi := insert_subset_insert g (ball_mono h g)
  rintro ⟨v,w⟩ he
  obtain ⟨hb,hh⟩ := mem_filter.mp he
  obtain ⟨hv,hw⟩ := mem_product.mp hb
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hi hv, hi hw⟩,h v hh⟩

lemma parent_lost {g v : V} (hv : v ∈ ball G g \ ball H g) :
    (v,parent G g v) ∈ edges G g \ edges H g ∧
    (parent G g v,v) ∈ edges G g \ edges H g := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
  have hn : v ∉ insert g (ball H g) :=
    fun hi => (mem_insert.mp hi).elim (mem_erase.mp h1).1 h2
  obtain ⟨ha,hb⟩ := parent_edge G h1
  exact ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,fun hx =>
    hn (mem_product.mp (mem_filter.mp hx).1).1⟩,
    mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1,fun hx =>
    hn (mem_product.mp (mem_filter.mp hx).1).2⟩⟩

/-- No two lost vertices charge the same directed tree edge, even
when one of them is the other's parent. -/
theorem lost (G H : Network V) (g : V) :
    2 * (ball G g \ ball H g).card ≤ (edges G g \ edges H g).card := by
  let D := ball G g \ ball H g
  let A := D.image (fun v => (v,parent G g v))
  let B := D.image (fun v => (parent G g v,v))
  have ha : A.card = D.card :=
    card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)
  have hb : B.card = D.card :=
    card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro e hea heb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hea
    obtain ⟨w,hw,he⟩ := mem_image.mp heb
    have h1 : parent G g w = v := congrArg Prod.fst he
    have h2 : w = parent G g v := congrArg Prod.snd he
    have hv' := (mem_sdiff.mp hv).1
    have hw' := (mem_sdiff.mp hw).1
    have hpg : parent G g w ≠ g := h1 ▸ (mem_erase.mp hv').1
    have hvg : v ∈ G.nb g := h1 ▸ ((parent_data G hw').2.2 hpg).1
    have hpg' : parent G g v ≠ g := h2 ▸ (mem_erase.mp hw').1
    exact ((parent_data G hv').2.2 hpg').2.1 hvg
  have hs : A ∪ B ⊆ edges G g \ edges H g := by
    intro e he
    rcases mem_union.mp he with hA|hB
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
      exact (parent_lost hv).1
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
      exact (parent_lost hv).2
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd, ha, hb, ← two_mul] at hh
  exact hh

theorem ball_bound (h : ∀ y, H.nb y ⊆ G.nb y) (g : V)
    (hg : (edges G g).card ≤ 2 * (insert g (ball G g)).card) :
    (edges H g).card ≤ 2 * (insert g (ball H g)).card := by
  have h₁ := lost G H g
  have h₂ := card_sdiff_add_card_eq_card (ball_mono h g)
  have h₃ := card_sdiff_add_card_eq_card (edges_mono h g)
  have h₄ := card_insert_le g (ball G g)
  rw [card_insert_of_notMem (show g ∉ ball H g from notMem_erase _ _)]
  omega

variable {C : Type*} [Fintype V] [Fintype C] {ℓ K : ℝ}

omit [Fintype V] in
theorem frame_of_subgraph {L M : V → Finset C} (F : Frame G L ℓ K)
    (h : ∀ y, H.nb y ⊆ G.nb y)
    (hm : ∀ y, ((univ \ M y).card : ℝ) ≤ ℓ^2) :
    Frame H M ℓ K :=
  ⟨F.min, F.large, F.size, F.hK, F.hq, F.threshold, F.win,
    fun y => (Nat.cast_le.mpr (card_le_card (h y))).trans (F.deg y),
    fun y => ball_bound h y (F.ball y), hm⟩

variable {W : Finset V} {x : V} {h : ℕ}

/-- Outside the pins, the bans charge at most one colour per pinned
neighbour and at most one extra colour at the tested site. -/
theorem list_bound (hc : sparseClosed G.nb h (W.erase x))
    (i : G.State C) (S : Finset V) (y : V) :
    (univ \ Free45.lists G W x i S y).card ≤ h := by
  by_cases hy : y ∈ W.erase x
  · simp [Free45.lists, hy]
  have sub : univ \ Free45.lists G W x i S y ⊆
      insert (i.val x) (((G.nb y) ∩ W.erase x).image i.val) := by
    intro a ha
    by_contra hn
    have hne : a ≠ i.val x := fun he => hn (mem_insert.mpr (Or.inl he))
    apply (mem_sdiff.mp ha).2
    apply (Free45.mem_lists hy).mpr
    refine ⟨?_, fun _ => hne⟩
    intro z hz hp he
    exact hn (mem_insert_of_mem (mem_image.mpr ⟨z, mem_inter.mpr ⟨hz, hp⟩, he.symm⟩))
  have hb : ((G.nb y) ∩ W.erase x).card + 1 ≤ h := hc y hy
  exact (card_le_card sub).trans
    ((card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans hb))

/-- Frame inheritance for every pinning under the sole local closure
bound. The subset S of extra exclusions is arbitrary. -/
theorem frame (F : Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hc : sparseClosed G.nb h (W.erase x)) (hh : (h : ℝ) ≤ ℓ ^ 2)
    (i : G.State C) (S : Finset V) :
    Frame (Free45.cut G (W.erase x)) (Free45.lists G W x i S) ℓ K :=
  frame_of_subgraph F (fun _ _ hy => ((Free45.mem_cut G).mp hy).2.2)
    (fun y => (Nat.cast_le.mpr (list_bound hc i S y)).trans hh)

end Inherit45

#print axioms Inherit45.lost
#print axioms Inherit45.ball_bound
#print axioms Inherit45.frame_of_subgraph
#print axioms Inherit45.list_bound
#print axioms Inherit45.frame
