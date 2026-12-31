module
public import Fibre44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Independent44: the two redraws of `Sweep.tex` as product experiments, ordinary lists

Ordinary case (`F = 1`), uniform (counting) measure.  `G : PaperB.Network V`, finite `V`, `C`.

* `LState G L`     : proper states with `s v ∈ L v` for arbitrary site lists `L : V → Finset C`.
* `Indep G A`      : no edge inside `A`.
* `act L s y`      : the actual list, `L y` minus the colours of the neighbours of `y`
                     (`act_eq`: `= L y ∩ G.legal y s`).
* `skip L m s y`   : `|act L s y| < m`; a skipped site keeps its old colour.
* `eff L m s y`    : the effective list, `{s y}` if skipped, otherwise `act L s y`.
* `lab L A m s`    : the label, i.e. the assignment outside `A` together with the skipped symbols
                     (`none` exactly at the drawn sites of `A`).
* `lab_eq_iff`     : `lab t = lab s ↔ t = s off A ∧ ∀ y ∈ A, t y ∈ eff s y`.
* `fibreEquiv`     : explicit bijection of the fibre through `s` with `∀ y : A, eff L m s y`.
* `experiment`     : `Fibre44.redraw (lab L A m)`, a `Rare44.Experiment`.  With `A = A(g,p)` it is
                     the first redraw, with `A = ⋃_{j ∈ C(g,p)} Y_j` the second.
* `P_eq`, `P_explicit` : the kernel is
                     `1{t = s off A} · ∏_{y ∈ A} 1{t y ∈ eff s y} / |eff s y|`.
* `product_law`    : `hit (∀ y ∈ I, B y (t y)) s = ∏_{y ∈ I} |eff s y ∩ B y| / |eff s y|`.
* `site_law`       : each drawn coordinate is uniform on its effective list.
* `groupEquiv`, `group_law` : reindexing the product by any map `grp : A → J` (children groups),
                     and the product law for events each read off one group.
* `groupOf`, `groupOf_eq` : the group map of a pairwise disjoint family `Y : J → Finset V`.
* `banList`, `bannedEquiv`, `bannedExperiment`, `banned_product_law` : the specialisation to
                     `↥(G.banned W x i S)` of `OneSite44`: lists pinned to `{i y}` on `W.erase x`,
                     forbidding `i x` on `S`, intersected on the overlap.
-/

noncomputable section
open scoped Classical
open Finset
open Rare44 (ind ind_pos ind_neg ind_nonneg mass Experiment)

namespace Independent44
open PaperB

variable {V C : Type*} [Fintype V] [Fintype C]

/-- Proper states with values in the site lists `L`. -/
abbrev LState (G : Network V) (L : V → Finset C) := {s : G.State C // ∀ v, s.val v ∈ L v}

/-- `A` is independent: no neighbour of a site of `A` lies in `A`. -/
def Indep (G : Network V) (A : Finset V) : Prop := ∀ y ∈ A, ∀ z ∈ G.nb y, z ∉ A

section Lists
variable {G : Network V} (L : V → Finset C)

/-- The actual list at `y`: colours of `L y` absent from the neighbours of `y`. -/
def act (s : LState G L) (y : V) : Finset C :=
  (L y).filter fun a => ∀ z ∈ G.nb y, a ≠ s.1.val z

/-- A skipped site: actual list shorter than the threshold `m`. -/
def skip (m : ℕ) (s : LState G L) (y : V) : Prop := (act L s y).card < m

/-- The effective list: the old colour at a skipped site, the actual list otherwise. -/
def eff (m : ℕ) (s : LState G L) (y : V) : Finset C :=
  if skip L m s y then {s.1.val y} else act L s y

/-- The label: the assignment outside `A` together with the skipped symbols in `A`. -/
def lab (A : Finset V) (m : ℕ) (s : LState G L) : V → Option C :=
  fun v => if v ∈ A ∧ ¬ skip L m s v then none else some (s.1.val v)

lemma act_eq (s : LState G L) (y : V) : act L s y = L y ∩ G.legal y s.1 := by
  ext a
  simp only [act, Network.legal, mem_filter, mem_inter, mem_univ, true_and]

lemma mem_act_self (s : LState G L) (y : V) : s.1.val y ∈ act L s y :=
  mem_filter.mpr ⟨s.2 y, fun z hz => s.1.2 y z hz⟩

lemma eff_subset_act (m : ℕ) (s : LState G L) (y : V) : eff L m s y ⊆ act L s y := by
  unfold eff
  split_ifs
  · exact singleton_subset_iff.mpr (mem_act_self L s y)
  · exact Subset.rfl

lemma act_congr {A : Finset V} (hA : Indep G A) {s t : LState G L} {y : V} (hy : y ∈ A)
    (h : ∀ v ∉ A, t.1.val v = s.1.val v) : act L t y = act L s y := by
  ext a
  simp only [act, mem_filter]
  refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => ?_
  rw [h z (hA y hy z hz)]

lemma skip_congr {A : Finset V} (hA : Indep G A) (m : ℕ) {s t : LState G L} {y : V}
    (hy : y ∈ A) (h : ∀ v ∉ A, t.1.val v = s.1.val v) : skip L m t y ↔ skip L m s y := by
  unfold skip
  rw [act_congr L hA hy h]

/-- Description of the fibres of the label. -/
theorem lab_eq_iff {A : Finset V} (hA : Indep G A) (m : ℕ) (s t : LState G L) :
    lab L A m t = lab L A m s ↔
      (∀ v ∉ A, t.1.val v = s.1.val v) ∧ ∀ y ∈ A, t.1.val y ∈ eff L m s y := by
  constructor
  · intro h
    have hoff : ∀ v ∉ A, t.1.val v = s.1.val v := by
      intro v hv
      have := congrFun h v
      simp only [lab, hv, false_and, ite_false] at this
      exact Option.some.inj this
    refine ⟨hoff, fun y hy => ?_⟩
    have hact := act_congr L hA hy hoff
    unfold eff
    split_ifs with hsk
    · have hskt : skip L m t y := (skip_congr L hA m hy hoff).mpr hsk
      have := congrFun h y
      simp only [lab, hy, true_and, hsk, hskt, not_true_eq_false, ite_false] at this
      exact mem_singleton.mpr (Option.some.inj this)
    · rw [← hact]
      exact mem_act_self L t y
  · rintro ⟨hoff, hin⟩
    funext v
    by_cases hv : v ∈ A
    · have hs := skip_congr L hA m hv hoff
      by_cases hsk : skip L m s v
      · have hval : t.1.val v = s.1.val v := by
          have := hin v hv
          simp only [eff, hsk, ite_true, mem_singleton] at this
          exact this
        simp only [lab, hv, true_and, hsk, hs.mpr hsk, not_true_eq_false, ite_false, hval]
      · have hskt : ¬ skip L m t v := fun h => hsk (hs.mp h)
        simp only [lab, hv, true_and, hsk, hskt, not_false_eq_true, ite_true]
    · simp only [lab, hv, false_and, ite_false, hoff v hv]

/-! ### The explicit bijection of a fibre with the product of effective lists -/

variable {A : Finset V} (m : ℕ)

/-- Glue a choice from the effective lists into the start `s`. -/
def glueFun (s : LState G L) (f : ∀ y : ↥A, ↥(eff L m s y.1)) : V → C :=
  fun v => if h : v ∈ A then (f ⟨v, h⟩).1 else s.1.val v

lemma glueFun_off (s : LState G L) (f : ∀ y : ↥A, ↥(eff L m s y.1)) {v : V} (hv : v ∉ A) :
    glueFun L m s f v = s.1.val v := by
  unfold glueFun
  simp [hv]

lemma glueFun_on (s : LState G L) (f : ∀ y : ↥A, ↥(eff L m s y.1)) {v : V} (hv : v ∈ A) :
    glueFun L m s f v = (f ⟨v, hv⟩).1 := by
  unfold glueFun
  simp [hv]

lemma glueFun_act (s : LState G L) (f : ∀ y : ↥A, ↥(eff L m s y.1)) {v : V} (hv : v ∈ A) :
    glueFun L m s f v ∈ act L s v := by
  rw [glueFun_on L m s f hv]
  exact eff_subset_act L m s v (f ⟨v, hv⟩).2

lemma glueFun_proper (hA : Indep G A) (s : LState G L) (f : ∀ y : ↥A, ↥(eff L m s y.1)) :
    G.proper (glueFun L m s f) := by
  intro v w hvw
  by_cases hv : v ∈ A
  · have hw : w ∉ A := hA v hv w hvw
    rw [glueFun_off L m s f hw]
    exact (mem_filter.mp (glueFun_act L m s f hv)).2 w hvw
  · rw [glueFun_off L m s f hv]
    by_cases hw : w ∈ A
    · exact ((mem_filter.mp (glueFun_act L m s f hw)).2 v ((G.sym v w).mp hvw)).symm
    · rw [glueFun_off L m s f hw]
      exact s.1.2 v w hvw

/-- The glued state. -/
def glue (hA : Indep G A) (s : LState G L) (f : ∀ y : ↥A, ↥(eff L m s y.1)) : LState G L :=
  ⟨⟨glueFun L m s f, glueFun_proper L m hA s f⟩, fun v => by
    by_cases hv : v ∈ A
    · exact (mem_filter.mp (glueFun_act L m s f hv)).1
    · change glueFun L m s f v ∈ L v
      rw [glueFun_off L m s f hv]
      exact s.2 v⟩

lemma glue_lab (hA : Indep G A) (s : LState G L) (f : ∀ y : ↥A, ↥(eff L m s y.1)) :
    lab L A m (glue L m hA s f) = lab L A m s :=
  (lab_eq_iff L hA m s _).mpr
    ⟨fun v hv => glueFun_off L m s f hv,
      fun y hy => by
        change glueFun L m s f y ∈ _
        rw [glueFun_on L m s f hy]
        exact (f ⟨y, hy⟩).2⟩

/-- **The fibre through `s` is the product of the effective lists over `y ∈ A`.** -/
def fibreEquiv (hA : Indep G A) (s : LState G L) :
    {t : LState G L // lab L A m t = lab L A m s} ≃ ∀ y : ↥A, ↥(eff L m s y.1) where
  toFun t y := ⟨t.1.1.val y.1, ((lab_eq_iff L hA m s t.1).mp t.2).2 y.1 y.2⟩
  invFun f := ⟨glue L m hA s f, glue_lab L m hA s f⟩
  left_inv t := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    funext v
    change glueFun L m s
      (fun y => ⟨t.1.1.val y.1, ((lab_eq_iff L hA m s t.1).mp t.2).2 y.1 y.2⟩) v = t.1.1.val v
    by_cases hv : v ∈ A
    · rw [glueFun_on L m s _ hv]
    · rw [glueFun_off L m s _ hv]
      exact (((lab_eq_iff L hA m s t.1).mp t.2).1 v hv).symm
  right_inv f := by
    funext y
    apply Subtype.ext
    change glueFun L m s f y.1 = (f y).1
    rw [glueFun_on L m s f y.2]

lemma fibreEquiv_apply (hA : Indep G A) (s : LState G L)
    (t : {t : LState G L // lab L A m t = lab L A m s})
    (y : ↥A) : (fibreEquiv L m hA s t y).1 = t.1.1.val y.1 := rfl

/-! ### The redraw and its product law -/

variable (A)

/-- The redraw at `A` with skip threshold `m`: uniform on the fibre of the label, i.e.
independent uniform draws from the actual lists at the non-skipped sites of `A`. -/
def experiment : Experiment (LState G L) := Fibre44.redraw (lab L A m)

variable {A}

theorem P_eq (hA : Indep G A) (s t : LState G L) :
    (experiment L A m).P s t =
      ind (lab L A m t = lab L A m s) / ∏ y : ↥A, ((eff L m s y.1).card : ℝ) := by
  rw [experiment, Fibre44.redraw_P, Fibre44.size_eq_prod _ s (fibreEquiv L m hA s)]
  simp only [Fintype.card_coe]

/-- Explicit product form of the kernel. -/
theorem P_explicit (hA : Indep G A) (s t : LState G L) :
    (experiment L A m).P s t =
      ind (∀ v ∉ A, t.1.val v = s.1.val v) *
        ∏ y : ↥A, ind (t.1.val y.1 ∈ eff L m s y.1) / (eff L m s y.1).card := by
  rw [P_eq L m hA, lab_eq_iff L hA m s t, Fibre44.ind_and, prod_div_distrib, mul_div_assoc]
  congr 2
  rw [← Fibre44.ind_forall]
  congr 1
  exact propext ⟨fun h y => h y.1 y.2, fun h y hy => h ⟨y, hy⟩⟩

lemma mass_coe_eq_card {β : Type*} (s : Finset β) (P : β → Prop) :
    mass (fun a : ↥s => P a.1) = ((s.filter P).card : ℝ) :=
  (PaperB.Network.card_filter_mass s P).symm

/-- **Product law.**  Coordinatewise events at sites of `A` are independent under the redraw,
each with the fraction of its effective list. -/
theorem product_law (hA : Indep G A) (s : LState G L) (B : V → C → Prop) (I : Finset ↥A) :
    (experiment L A m).hit (fun t => ∀ y ∈ I, B y.1 (t.1.val y.1)) s =
      ∏ y ∈ I, (((eff L m s y.1).filter (B y.1)).card : ℝ) / (eff L m s y.1).card := by
  rw [experiment, Fibre44.fibre_prod (lab L A m) s (fibreEquiv L m hA s)
    (fun y t => B y.1 (t.1.val y.1)) (fun y a => B y.1 a.1) (fun _ _ => Iff.rfl) I]
  refine prod_congr rfl fun y _ => ?_
  rw [mass_coe_eq_card, Fintype.card_coe]

/-- Each drawn coordinate is uniform on its effective list. -/
theorem site_law (hA : Indep G A) (s : LState G L) {y : V} (hy : y ∈ A) (a : C) :
    (experiment L A m).hit (fun t => t.1.val y = a) s =
      (if a ∈ eff L m s y then 1 else 0) / (eff L m s y).card := by
  have h := product_law L m hA s (fun _ b => b = a) {⟨y, hy⟩}
  rw [prod_singleton] at h
  simp only [mem_singleton, forall_eq] at h
  rw [h]
  congr 1
  split_ifs with ha
  · norm_cast
    rw [card_eq_one]
    refine ⟨a, ?_⟩
    ext b
    simp only [mem_filter, mem_singleton]
    exact ⟨And.right, fun hb => ⟨hb ▸ ha, hb⟩⟩
  · norm_cast
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro b hb rfl
    exact ha hb

/-! ### Reindexing the product by groups of children -/

/-- Any map `grp` from the sites to groups reindexes the product as a product over groups of
products over each group. -/
def groupEquiv {ι J : Type*} (grp : ι → J) (S : ι → Type*) :
    (∀ y, S y) ≃ ∀ j, ∀ y : {y // grp y = j}, S y.1 where
  toFun f _ y := f y.1
  invFun g y := g (grp y) ⟨y, rfl⟩
  left_inv _ := rfl
  right_inv g := by
    funext j y
    obtain ⟨y, rfl⟩ := y
    rfl

/-- The size of one group space. -/
lemma group_card {J : Type*} (s : LState G L) (grp : ↥A → J) (j : J) :
    Fintype.card (∀ y : {y : ↥A // grp y = j}, ↥(eff L m s y.1.1)) =
      ∏ y : {y : ↥A // grp y = j}, (eff L m s y.1.1).card := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]

/-- **Group product law.**  If each event `E j` is read off the colours of group `j` through
`B j`, simultaneous events have product probability, with per-group fraction
`|{choices in the group's effective lists satisfying B j}| / ∏_{y ∈ group} |eff s y|`. -/
theorem group_law {J : Type*} [Fintype J] (hA : Indep G A) (s : LState G L) (grp : ↥A → J)
    (E : J → LState G L → Prop) (B : ∀ j, ({y : ↥A // grp y = j} → C) → Prop)
    (hEB : ∀ j (t : {t : LState G L // lab L A m t = lab L A m s}),
      E j t.1 ↔ B j (fun y => t.1.1.val y.1.1))
    (I : Finset J) :
    (experiment L A m).hit (fun t => ∀ j ∈ I, E j t) s =
      ∏ j ∈ I, mass (fun g : (∀ y : {y : ↥A // grp y = j}, ↥(eff L m s y.1.1)) =>
          B j (fun y => (g y).1)) /
        (∏ y : {y : ↥A // grp y = j}, ((eff L m s y.1.1).card : ℝ)) := by
  rw [experiment, Fibre44.fibre_prod (lab L A m) s
    ((fibreEquiv L m hA s).trans (groupEquiv grp fun y : ↥A => ↥(eff L m s y.1)))
    E (fun j g => B j (fun y => (g y).1)) (fun j t => hEB j t) I]
  refine prod_congr rfl fun j _ => ?_
  rw [group_card L m s grp j]
  push_cast
  rfl

/-- The group of a site of `⋃_j Y j`. -/
lemma exists_group {J : Type*} [Fintype J] (Y : J → Finset V) (y : ↥(univ.biUnion Y)) :
    ∃ j, y.1 ∈ Y j := by
  obtain ⟨j, _, h⟩ := mem_biUnion.mp y.2
  exact ⟨j, h⟩

def groupOf {J : Type*} [Fintype J] (Y : J → Finset V) (y : ↥(univ.biUnion Y)) : J :=
  Classical.choose (exists_group Y y)

lemma groupOf_mem {J : Type*} [Fintype J] (Y : J → Finset V) (y : ↥(univ.biUnion Y)) :
    y.1 ∈ Y (groupOf Y y) :=
  Classical.choose_spec (exists_group Y y)

/-- For a pairwise disjoint family the group of a site is the unique part containing it. -/
lemma groupOf_eq {J : Type*} [Fintype J] (Y : J → Finset V)
    (hdisj : Pairwise fun j k => Disjoint (Y j) (Y k)) (y : ↥(univ.biUnion Y)) (j : J) :
    groupOf Y y = j ↔ y.1 ∈ Y j := by
  constructor
  · rintro rfl
    exact groupOf_mem Y y
  · intro h
    by_contra hne
    exact disjoint_left.mp (hdisj hne) (groupOf_mem Y y) h

end Lists

/-! ### Specialisation to the fibres `↥(G.banned W x i S)` of `OneSite44` -/

section Banned
variable (G : Network V)

/-- Lists of `banned W x i S`: `{i y}` on `W.erase x`, all colours but `i x` on `S`, the
intersection of both on the overlap, everything elsewhere. -/
def banList (W : Finset V) (x : V) (i : G.State C) (S : Finset V) (y : V) : Finset C :=
  univ.filter fun a => (y ∈ W.erase x → a = i.val y) ∧ (y ∈ S → a ≠ i.val x)

lemma mem_banList (W : Finset V) (x : V) (i : G.State C) (S : Finset V) (y : V) (a : C) :
    a ∈ banList G W x i S y ↔ (y ∈ W.erase x → a = i.val y) ∧ (y ∈ S → a ≠ i.val x) := by
  simp only [banList, mem_filter, mem_univ, true_and]

lemma banList_eq (W : Finset V) (x : V) (i : G.State C) (S : Finset V) (y : V) :
    banList G W x i S y =
      (if y ∈ W.erase x then {i.val y} else univ) ∩
        (if y ∈ S then univ.erase (i.val x) else univ) := by
  ext a
  rw [mem_banList, mem_inter]
  by_cases h1 : y ∈ W.erase x <;> by_cases h2 : y ∈ S <;>
    simp only [h1, h2, ite_true, ite_false, mem_singleton, Finset.mem_erase, mem_univ, and_true,
      true_implies, false_implies, and_self, true_and]

/-- `banned W x i S` is the set of list-constrained proper states for `banList`. -/
def bannedEquiv (W : Finset V) (x : V) (i : G.State C) (S : Finset V) :
    ↥(G.banned W x i S) ≃ LState G (banList G W x i S) where
  toFun s := ⟨s.1, fun v => (mem_banList G W x i S v _).mpr
    ⟨fun hv => (mem_filter.mp s.2).2.1 v hv, fun hv => (mem_filter.mp s.2).2.2 v hv⟩⟩
  invFun u := ⟨u.1, mem_filter.mpr ⟨mem_univ _,
    fun v hv => ((mem_banList G W x i S v _).mp (u.2 v)).1 hv,
    fun v hv => ((mem_banList G W x i S v _).mp (u.2 v)).2 hv⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {G}
variable (W : Finset V) (x : V) (i : G.State C) (S : Finset V) (A : Finset V) (m : ℕ)

/-- The label on `↥(banned W x i S)`. -/
def bLab (s : ↥(G.banned W x i S)) : V → Option C :=
  lab (banList G W x i S) A m (bannedEquiv G W x i S s)

/-- The redraw at `A` on `Ω = ↥(G.banned W x i S)`. -/
def bannedExperiment : Experiment ↥(G.banned W x i S) := Fibre44.redraw (bLab W x i S A m)

variable {A}

/-- The fibre of the banned label through `s` as the product of effective lists. -/
def bannedFibreEquiv (hA : Indep G A) (s : ↥(G.banned W x i S)) :
    {t // bLab W x i S A m t = bLab W x i S A m s} ≃
      ∀ y : ↥A, ↥(eff (banList G W x i S) m (bannedEquiv G W x i S s) y.1) :=
  ((bannedEquiv G W x i S).subtypeEquiv fun _ => Iff.rfl).trans
    (fibreEquiv (banList G W x i S) m hA (bannedEquiv G W x i S s))

/-- **Product law on `↥(banned W x i S)`.** -/
theorem banned_product_law (hA : Indep G A) (s : ↥(G.banned W x i S)) (B : V → C → Prop)
    (I : Finset ↥A) :
    (bannedExperiment W x i S A m).hit (fun t => ∀ y ∈ I, B y.1 (t.1.val y.1)) s =
      ∏ y ∈ I, (((eff (banList G W x i S) m (bannedEquiv G W x i S s) y.1).filter
          (B y.1)).card : ℝ) /
        (eff (banList G W x i S) m (bannedEquiv G W x i S s) y.1).card := by
  rw [bannedExperiment, Fibre44.fibre_prod (bLab W x i S A m) s
    (bannedFibreEquiv W x i S m hA s)
    (fun y t => B y.1 (t.1.val y.1)) (fun y a => B y.1 a.1) (fun _ _ => Iff.rfl) I]
  refine prod_congr rfl fun y _ => ?_
  rw [mass_coe_eq_card, Fintype.card_coe]

/-- The banned redraw is the list redraw transported along `bannedEquiv`. -/
theorem bannedExperiment_P (s t : ↥(G.banned W x i S)) :
    (bannedExperiment W x i S A m).P s t =
      (experiment (banList G W x i S) A m).P (bannedEquiv G W x i S s)
        (bannedEquiv G W x i S t) := by
  rw [bannedExperiment, experiment, Fibre44.redraw_P, Fibre44.redraw_P]
  congr 1
  unfold Fibre44.size Rare44.mass
  exact (bannedEquiv G W x i S).sum_comp
    (fun u => ind (lab (banList G W x i S) A m u =
      lab (banList G W x i S) A m (bannedEquiv G W x i S s)))

/-- The actual list of a banned state at `y` is `banList y ∩ legal y`. -/
lemma banned_act (s : ↥(G.banned W x i S)) (y : V) :
    act (banList G W x i S) (bannedEquiv G W x i S s) y =
      banList G W x i S y ∩ G.legal y s.1 :=
  act_eq _ _ y

end Banned

end Independent44

#print axioms Independent44.act_eq
#print axioms Independent44.lab_eq_iff
#print axioms Independent44.fibreEquiv
#print axioms Independent44.experiment
#print axioms Independent44.P_eq
#print axioms Independent44.P_explicit
#print axioms Independent44.product_law
#print axioms Independent44.site_law
#print axioms Independent44.groupEquiv
#print axioms Independent44.group_card
#print axioms Independent44.group_law
#print axioms Independent44.groupOf_eq
#print axioms Independent44.banList_eq
#print axioms Independent44.bannedEquiv
#print axioms Independent44.bannedExperiment
#print axioms Independent44.bannedFibreEquiv
#print axioms Independent44.banned_product_law
#print axioms Independent44.bannedExperiment_P
#print axioms Independent44.banned_act
