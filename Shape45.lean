module
public import Independent44

@[expose] public section

/-! # The radius-two geometry of the local experiments

Each direction in the breadth-first tree at g contains one neighbour of g
and the distance-two vertices that chose that neighbour as their parent.
We delete directions containing endpoints of non-tree edges, the direction of
the distinguished site x, and the optional parent p. A missing parent may
be encoded by p = g. Non-tree edges are counted with both orientations.

No assumptions on triangles or on the size of the graph are needed for
the deterministic implication. A bound on the surplus of the ball bounds
the number of deleted directions.
-/
noncomputable section
open Finset
open scoped Classical
open PaperB Independent44
namespace Shape45

variable {V : Type*} (G : Network V) (g p x : V)

/-- The punctured radius-two ball. -/
def ball : Finset V :=
  (G.nb g ∪ (G.nb g).biUnion G.nb).erase g

/-- Direction of the vertex in the rooted breadth-first tree.
Outside the punctured ball its value is immaterial. -/
def dir (v : V) : V :=
  if v ∈ G.nb g then v else
  if h : ∃ j ∈ G.nb g, v ∈ G.nb j then Classical.choose h else g

/-- The edges of the breadth-first tree away from the root. -/
def tree (v w : V) : Prop :=
  (v ∈ G.nb g ∧ w ∉ G.nb g ∧ dir G g w = v) ∨
  (w ∈ G.nb g ∧ v ∉ G.nb g ∧ dir G g v = w)

/-- Directed non-tree edges. Every non-tree edge is counted twice. -/
def extra : Finset (V × V) :=
  (ball G g ×ˢ ball G g).filter fun e => e.2 ∈ G.nb e.1 ∧ ¬tree G g e.1 e.2

/-- Directions to be deleted. -/
def removed : Finset V :=
  insert p (insert (dir G g x) ((extra G g).image (fun e => dir G g e.1)))

/-- Retained children. -/
def I : Finset V := G.nb g \ removed G g p x

/-- First experiment. Omit the parent, the distinguished site and all
    endpoints of edges in the neighbourhood of the centre. -/
def S : Finset V :=
  (G.nb g).filter fun j => j ≠ p ∧ j ≠ x ∧ ∀ v ∈ G.nb j, v ∉ G.nb g

/-- Second experiment, one set per direction. -/
def Y (j : V) : Finset V := (G.nb j).erase g

def U : Finset V := (I G g p x).biUnion (Y G g)

variable {g p x} {j k v w : V}

lemma dir_child (hj : j ∈ G.nb g) : dir G g j = j := by
  simp [dir, hj]

lemma mem_ball_child (hj : j ∈ G.nb g) : j ∈ ball G g :=
  mem_erase.mpr ⟨fun he => G.loopless _ (he ▸ hj), mem_union_left _ hj⟩

lemma mem_ball_grand (hj : j ∈ G.nb g) (hv : v ∈ Y G g j) : v ∈ ball G g :=
  mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_union_right _ (mem_biUnion.mpr
    ⟨j, hj, (mem_erase.mp hv).2⟩)⟩

lemma dir_parent (hv : v ∈ ball G g) (hn : v ∉ G.nb g) :
    dir G g v ∈ G.nb g ∧ v ∈ G.nb (dir G g v) := by
  have h : ∃ j ∈ G.nb g, v ∈ G.nb j :=
    mem_biUnion.mp ((mem_union.mp (mem_erase.mp hv).2).resolve_left hn)
  unfold dir
  rw [ite_eq_right hn, dite_eq_left h]
  exact Classical.choose_spec h

lemma I_mem (hj : j ∈ I G g p x) : j ∈ G.nb g := (mem_sdiff.mp hj).1

lemma avoid_x (hj : j ∈ I G g p x) (hdir : dir G g v = j) : v ≠ x := by
  rintro rfl
  exact (mem_sdiff.mp hj).2
    (mem_insert_of_mem (mem_insert.mpr (Or.inl hdir.symm)))

lemma tree_of_kept (hj : j ∈ I G g p x) (hdir : dir G g v = j)
    (hv : v ∈ ball G g) (hw : w ∈ ball G g) (he : w ∈ G.nb v) : tree G g v w := by
  by_contra hn
  have h : (v,w) ∈ extra G g :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, he, hn⟩
  exact (mem_sdiff.mp hj).2
    (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨(v,w), h, hdir⟩)))

lemma grand (hj : j ∈ I G g p x) (hv : v ∈ Y G g j) :
    v ∉ G.nb g ∧ dir G g v = j := by
  have h := I_mem G hj
  have ht := tree_of_kept G hj (dir_child G h) (mem_ball_child G h)
    (mem_ball_grand G h hv) (mem_erase.mp hv).2
  exact (ht.resolve_right (fun hh => hh.2.1 h)).2

lemma I_sub_S (g p x : V) : I G g p x ⊆ S G g p x := by
  intro j hj
  have h := I_mem G hj
  refine mem_filter.mpr ⟨h, ?_, avoid_x G hj (dir_child G h), ?_⟩
  · rintro rfl
    exact (mem_sdiff.mp hj).2 (mem_insert_self _ _)
  · intro v hv hv'
    have hne : v ≠ g := fun he => G.loopless _ (he ▸ hv')
    exact (grand G hj (mem_erase.mpr ⟨hne, hv⟩)).1 hv'

lemma S_sub (g p x : V) : S G g p x ⊆ G.nb g :=
  fun _ h => (mem_filter.mp h).1

lemma S_indep (g p x : V) : Indep G (S G g p x) :=
  fun _ hj v hv hv' => (mem_filter.mp hj).2.2.2 v hv (S_sub G g p x hv')

lemma I_indep (g p x : V) : Indep G (I G g p x) :=
  fun j hj v hv hv' => S_indep G g p x j (I_sub_S G g p x hj) v hv (I_sub_S G g p x hv')

lemma grand_neighbour (hj : j ∈ I G g p x) (hv : v ∈ Y G g j)
    (hw : w ∈ ball G g) (he : w ∈ G.nb v) : w = j := by
  obtain ⟨hng, hd⟩ := grand G hj hv
  have ht := tree_of_kept G hj hd (mem_ball_grand G (I_mem G hj) hv) hw he
  exact ((ht.resolve_left (fun hh => hng hh.1)).2.2.symm.trans hd)

lemma unique (hj : j ∈ I G g p x) (hk : k ∈ I G g p x)
    (hv : v ∈ Y G g j) (hw : v ∈ Y G g k) : j = k :=
  (grand G hj hv).2.symm.trans (grand G hk hw).2

lemma disjoint (hj : j ∈ I G g p x) (hk : k ∈ I G g p x)
    (hne : j ≠ k) : Disjoint (Y G g j) (Y G g k) :=
  disjoint_left.mpr fun _ hv hw => hne (unique G hj hk hv hw)

lemma U_avoids (hv : v ∈ U G g p x) : v ≠ g ∧ v ∉ G.nb g ∧ v ≠ x := by
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  exact ⟨(mem_erase.mp hv).1, (grand G hj hv).1, avoid_x G hj (grand G hj hv).2⟩

lemma U_indep (g p x : V) : Indep G (U G g p x) := by
  intro v hv w he hw
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨k,hk,hw⟩ := mem_biUnion.mp hw
  have hwj := grand_neighbour G hj hv (mem_ball_grand G (I_mem G hk) hw) he
  exact (grand G hk hw).1 (hwj.symm ▸ I_mem G hj)

lemma Y_indep (hj : j ∈ I G g p x) : Indep G (Y G g j) :=
  fun _ hv _ he hw =>
    U_indep G g p x _ (mem_biUnion.mpr ⟨j,hj,hv⟩) _ he (mem_biUnion.mpr ⟨j,hj,hw⟩)

lemma child_out (hj : j ∈ I G g p x) : j ∉ U G g p x :=
  fun h => (U_avoids G h).2.1 (I_mem G hj)

lemma child_local (_hj : j ∈ I G g p x) (hv : v ∈ G.nb j) (hu : v ∈ U G g p x) :
    v ∈ Y G g j := mem_erase.mpr ⟨(U_avoids G hu).1, hv⟩

/-- Every child uses exactly its own branch for the first experiment. -/
theorem S_child_eq (hj : j ∈ I G g p x) : S G j g x = Y G g j := by
  ext v
  constructor
  · intro hv
    exact mem_erase.mpr ⟨(mem_filter.mp hv).2.1, (mem_filter.mp hv).1⟩
  · intro hv
    refine mem_filter.mpr ⟨(mem_erase.mp hv).2, (mem_erase.mp hv).1,
      avoid_x G hj (grand G hj hv).2, ?_⟩
    intro w he hw
    by_cases h : w = g
    · exact (grand G hj hv).1 ((G.sym _ _).mp (h ▸ he))
    · exact Y_indep G hj _ hv w he (mem_erase.mpr ⟨h,hw⟩)

theorem removed_card (g p x : V) : (removed G g p x).card ≤ (extra G g).card + 2 := by
  unfold removed
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)) _)

theorem cost (g p x : V) : (G.nb g \ I G g p x).card ≤ (extra G g).card + 2 := by
  refine (card_le_card ?_).trans (removed_card G g p x)
  intro j hj
  exact of_not_not fun hn => (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, hn⟩)

theorem cost_S (g p x : V) : (G.nb g \ S G g p x).card ≤ (extra G g).card + 2 := by
  refine (card_le_card ?_).trans (cost G g p x)
  intro j hj
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, fun hi => (mem_sdiff.mp hj).2 (I_sub_S G g p x hi)⟩

/-- Geometry for any subcollection, indexed by the retained good children. -/
theorem branch_data {A : Finset V} (hA : A ⊆ I G g p x) :
    let D := fun j : ↥A => Y G g j.1
    let W := univ.biUnion D
    Indep G W ∧
    (Pairwise fun j k => Disjoint (D j) (D k)) ∧
    (∀ j : ↥A, j.1 ∉ W ∧ (∀ v ∈ G.nb j.1, v ∈ W → v ∈ D j)) ∧
    (∀ v ∈ W, v ≠ g ∧ v ∉ G.nb g ∧ v ≠ x) := by
  intro D W
  have hW : W ⊆ U G g p x := by
    intro v hv
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨j.1,hA j.2,hj⟩
  exact ⟨fun y hy z hz hz' => U_indep G g p x y (hW hy) z hz (hW hz'),
    fun j k hne => disjoint G (hA j.2) (hA k.2) (fun he => hne (Subtype.ext he)),
    fun j => ⟨fun hj => child_out G (hA j.2) (hW hj),
      fun _ hv hu => child_local G (hA j.2) hv (hW hu)⟩,
    fun _ hv => U_avoids G (hW hv)⟩

/-- Directed edges in the induced radius-two ball, including the centre. -/
def edges (g : V) : Finset (V × V) :=
  ((insert g (ball G g)) ×ˢ (insert g (ball G g))).filter fun e => e.2 ∈ G.nb e.1

def parent (g v : V) : V := if v ∈ G.nb g then g else dir G g v

lemma parent_data (hv : v ∈ ball G g) :
    parent G g v ∈ insert g (ball G g) ∧ parent G g v ∈ G.nb v ∧
    (parent G g v ≠ g → parent G g v ∈ G.nb g ∧ v ∉ G.nb g ∧ dir G g v = parent G g v) := by
  by_cases h : v ∈ G.nb g
  · simp only [parent, h, ite_true]
    exact ⟨mem_insert_self _ _, (G.sym _ _).mp h, fun he => False.elim (he rfl)⟩
  · obtain ⟨hp,ha⟩ := dir_parent G hv h
    unfold parent
    rw [ite_eq_right h]
    exact ⟨mem_insert_of_mem (mem_ball_child G hp), (G.sym _ _).mp ha, fun _ => ⟨hp,h,rfl⟩⟩

lemma parent_edge (hv : v ∈ ball G g) :
    (v,parent G g v) ∈ edges G g \ extra G g ∧
    (parent G g v,v) ∈ edges G g \ extra G g := by
  obtain ⟨h1,h2,h3⟩ := parent_data G hv
  have h4 : v ∈ insert g (ball G g) := mem_insert_of_mem hv
  constructor
  · refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h4,h1⟩,h2⟩, ?_⟩
    intro hx
    obtain ⟨hb,_,hn⟩ := mem_filter.mp hx
    exact hn (Or.inr (h3 (mem_erase.mp (mem_product.mp hb).2).1))
  · refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1,h4⟩,(G.sym _ _).mp h2⟩, ?_⟩
    intro hx
    obtain ⟨hb,_,hn⟩ := mem_filter.mp hx
    exact hn (Or.inl (h3 (mem_erase.mp (mem_product.mp hb).1).1))

lemma extra_sub (g : V) : extra G g ⊆ edges G g := by
  rintro ⟨v,w⟩ he
  obtain ⟨hb,hh,_⟩ := mem_filter.mp he
  obtain ⟨hv,hw⟩ := mem_product.mp hb
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert_of_mem hv, mem_insert_of_mem hw⟩, hh⟩

/-- Directed surplus = directed edge count minus twice the number of non-root vertices. -/
theorem extra_card (g : V) :
    (extra G g).card + 2 * (ball G g).card = (edges G g).card := by
  let A := (ball G g).image (fun v => (v, parent G g v))
  let B := (ball G g).image (fun v => (parent G g v, v))
  have ha : A.card = (ball G g).card :=
    card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he)
  have hb : B.card = (ball G g).card :=
    card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro e hea heb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hea
    obtain ⟨w,hw,he⟩ := mem_image.mp heb
    have h1 : parent G g w = v := congrArg Prod.fst he
    have h2 : w = parent G g v := congrArg Prod.snd he
    have hpg : parent G g w ≠ g := h1 ▸ (mem_erase.mp hv).1
    have hvg : v ∈ G.nb g := h1 ▸ ((parent_data G hw).2.2 hpg).1
    have hpg' : parent G g v ≠ g := h2 ▸ (mem_erase.mp hw).1
    exact ((parent_data G hv).2.2 hpg').2.1 hvg
  have hsplit : edges G g \ extra G g = A ∪ B := by
    ext e
    obtain ⟨v,w⟩ := e
    constructor
    · intro he
      obtain ⟨hs,hn⟩ := mem_sdiff.mp he
      obtain ⟨hm,he'⟩ := mem_filter.mp hs
      have hve : w ∈ G.nb v := he'
      obtain ⟨hv,hw⟩ := mem_product.mp hm
      rcases mem_insert.mp hv with hv|hv
      · change v = g at hv
        subst v
        refine mem_union_right _ (mem_image.mpr ⟨w,mem_ball_child G hve,?_⟩)
        simp only [parent, hve, ite_true]
      rcases mem_insert.mp hw with hw|hw
      · change w = g at hw
        subst w
        refine mem_union_left _ (mem_image.mpr ⟨v,hv,?_⟩)
        simp only [parent, (G.sym _ _).mp hve, ite_true]
      have ht : tree G g v w := of_not_not fun h =>
        hn (mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,hve,h⟩)
      rcases ht with ⟨_,hnh,hdir⟩ | ⟨_,hnh,hdir⟩
      · refine mem_union_right _ (mem_image.mpr ⟨w,hw,?_⟩)
        simp only [parent, hnh, ite_false, hdir]
      · refine mem_union_left _ (mem_image.mpr ⟨v,hv,?_⟩)
        simp only [parent, hnh, ite_false, hdir]
    · intro he
      rcases mem_union.mp he with hem|hem
      · obtain ⟨u,hu,heq⟩ := mem_image.mp hem
        exact heq ▸ (parent_edge G hu).1
      · obtain ⟨u,hu,heq⟩ := mem_image.mp hem
        exact heq ▸ (parent_edge G hu).2
  have hc := card_sdiff_add_card_eq_card (extra_sub G g)
  rw [hsplit, card_union_of_disjoint hd, ha, hb] at hc
  omega

/-- In a ball with at most one cycle the first and second experiments
    both omit at most four neighbours, counting x and p. -/
theorem cost_unicyclic (g p x : V)
    (h : (edges G g).card ≤ 2 * (insert g (ball G g)).card) :
    (G.nb g \ I G g p x).card ≤ 4 ∧ (G.nb g \ S G g p x).card ≤ 4 := by
  have h1 := extra_card G g
  have h2 := card_insert_le g (ball G g)
  have h3 := cost G g p x
  have h4 := cost_S G g p x
  omega

end Shape45
#print axioms Shape45.branch_data
#print axioms Shape45.S_child_eq
#print axioms Shape45.extra_card
#print axioms Shape45.cost_unicyclic
