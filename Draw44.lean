module
public import Independent44
public import Coupons38

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Draw44: the list-colouring redraw as a coupon run

Bridge between `Independent44` (the redraw at an independent set `A` with skip threshold `m`)
and `Coupons38` (`PaperB.Coupon.run` of independent draws).

* `unif E hE`        : the uniform `Coupon.Draw` on a nonempty list `E`.
  `unif_atom`, `unif_atom_half`, `unif_sq`, `collision_unif` : atom `≤ 1/|E|`, squared mass
                       `∑ p_i^2 = 1/|E|`, collision of a list of uniform draws.
* `box A E g`        : functions agreeing with `g` off `A` with values in `E y` on `A`.
* `box_run`          : **general product theorem**.  For a duplicate free list `ys` of sites,
                       `∑_{h ∈ box ys E g} f (T \ h(ys)) = (∏ |E y|) · run f (unif E y)_{y ∈ ys} T`.
* `expect X Φ ω`     : expectation after an experiment, `hit_eq_expect`.
* `expect_eq_box`    : expectation under the redraw is the uniform average over the box of the
                       effective lists (explicit random assignment via `Independent44.glue`).
* `expect_run`       : **exact equality**: for an enumeration `ys` of `A` without repetition,
                       `E[f (S \ outputs on A)] = run f (unif (eff y))_{y ∈ ys} S`.
* `hit_small_run`    : the same for the event `|S \ outputs| ≤ r` and `Coupon.small r`.
* `window`, `window_toList` : instance of `Coupon.window_of_rows`.
-/

noncomputable section
open scoped Classical
open Finset Real
open Rare44 (ind ind_pos ind_neg ind_nonneg mass Experiment)

namespace Draw44
open PaperB

/-! ### The uniform draw on a nonempty list -/

section Unif
variable {C : Type*} [Fintype C]

/-- Uniform draw on a nonempty list `E`. -/
def unif (E : Finset C) (hE : E.Nonempty) : Coupon.Draw C where
  p i := if i ∈ E then 1 / (E.card : ℝ) else 0
  pos i := by split_ifs <;> positivity
  total := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    have : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
    field_simp

lemma unif_p (E : Finset C) (hE : E.Nonempty) (i : C) :
    (unif E hE).p i = if i ∈ E then 1 / (E.card : ℝ) else 0 := rfl

/-- Atom bound. -/
lemma unif_atom (E : Finset C) (hE : E.Nonempty) (i : C) : (unif E hE).p i ≤ 1 / E.card := by
  rw [unif_p]
  split_ifs
  · exact le_rfl
  · positivity

/-- Atom at most `1/2` as soon as the list has at least two colours (or misses `i`). -/
lemma unif_atom_half (E : Finset C) (hE : E.Nonempty) {i : C} (h : i ∈ E → 2 ≤ E.card) :
    (unif E hE).p i ≤ 1 / 2 := by
  rw [unif_p]
  split_ifs with hi
  · have : (2 : ℝ) ≤ E.card := by exact_mod_cast h hi
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · norm_num

/-- Squared mass of the uniform draw. -/
lemma unif_sq (E : Finset C) (hE : E.Nonempty) : ∑ i, (unif E hE).p i ^ 2 = 1 / E.card := by
  have hc : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have h : ∀ i, (unif E hE).p i ^ 2 = if i ∈ E then (1 / (E.card : ℝ)) ^ 2 else 0 := by
    intro i
    rw [unif_p]
    split_ifs <;> simp
  rw [sum_congr rfl fun i _ => h i, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul]
  field_simp

/-- Collision of a list of uniform draws. -/
lemma collision_unif {ι : Type*} (ys : List ι) (E : ι → Finset C) (hE : ∀ y, (E y).Nonempty) :
    Coupon.collision (ys.map fun y => unif (E y) (hE y)) =
      (ys.map fun y => 1 / ((E y).card : ℝ)).sum := by
  unfold Coupon.collision
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun y _ => unif_sq (E y) (hE y)

end Unif

/-! ### General product theorem: uniform box of lists versus `Coupon.run` -/

section Box
variable {V C : Type*} [Fintype V] [Fintype C]

/-- Assignments agreeing with `g` off `A`, with value in `E y` at each `y ∈ A`. -/
def box (A : Finset V) (E : V → Finset C) (g : V → C) : Finset (V → C) :=
  univ.filter fun h => (∀ z ∉ A, h z = g z) ∧ ∀ y ∈ A, h y ∈ E y

lemma mem_box {A : Finset V} {E : V → Finset C} {g h : V → C} :
    h ∈ box A E g ↔ (∀ z ∉ A, h z = g z) ∧ ∀ y ∈ A, h y ∈ E y := by
  simp only [box, mem_filter, mem_univ, true_and]

lemma box_empty (E : V → Finset C) (g : V → C) : box ∅ E g = {g} := by
  ext h
  rw [mem_box, mem_singleton]
  constructor
  · rintro ⟨hoff, -⟩
    exact funext fun z => hoff z (notMem_empty z)
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun y hy => absurd hy (notMem_empty y)⟩

lemma box_insert_fibre (E : V → Finset C) (g : V → C) {y : V} {A : Finset V} (hy : y ∉ A)
    {c : C} (hc : c ∈ E y) :
    (box (insert y A) E g).filter (fun h => h y = c) = box A E (Function.update g y c) := by
  ext h
  rw [mem_filter, mem_box, mem_box]
  constructor
  · rintro ⟨⟨hoff, hin⟩, rfl⟩
    refine ⟨fun z hz => ?_, fun x hx => hin x (mem_insert_of_mem hx)⟩
    by_cases hzy : z = y
    · subst hzy
      rw [Function.update_self]
    · rw [Function.update_of_ne hzy]
      exact hoff z fun h' => (mem_insert.mp h').elim hzy hz
  · rintro ⟨hoff, hin⟩
    have hyc : h y = c := by rw [hoff y hy, Function.update_self]
    refine ⟨⟨fun z hz => ?_, fun x hx => ?_⟩, hyc⟩
    · have hzy : z ≠ y := fun h' => hz (h' ▸ mem_insert_self y A)
      rw [hoff z fun h' => hz (mem_insert_of_mem h'), Function.update_of_ne hzy]
    · rcases mem_insert.mp hx with rfl | hx
      · exact hyc ▸ hc
      · exact hin x hx

/-- Summing over the box of `insert y A` is summing over the value at `y`, then the box of `A`. -/
lemma sum_box_insert (E : V → Finset C) (Φ : (V → C) → ℝ) {y : V} {A : Finset V} (hy : y ∉ A)
    (g : V → C) :
    ∑ h ∈ box (insert y A) E g, Φ h =
      ∑ c ∈ E y, ∑ h ∈ box A E (Function.update g y c), Φ h := by
  rw [← sum_fiberwise_of_maps_to (g := fun h : V → C => h y) (t := E y)
    (fun h hh => (mem_box.mp hh).2 y (mem_insert_self y A))]
  exact sum_congr rfl fun c hc => by rw [box_insert_fibre E g hy hc]

/-- **General product theorem.**  For any duplicate free list of sites with nonempty lists,
the sum over the box of `f` of the prescribed set `T` with all outputs removed is the size of
the box times the coupon run of the individual uniform draws, in the order of the list. -/
theorem box_run (f : Finset C → ℝ) (E : V → Finset C) (hE : ∀ y, (E y).Nonempty)
    (ys : List V) (hnd : ys.Nodup) (T : Finset C) (g : V → C) :
    ∑ h ∈ box ys.toFinset E g, f (T \ ys.toFinset.image h) =
      (ys.map fun y => ((E y).card : ℝ)).prod *
        Coupon.run f (ys.map fun y => unif (E y) (hE y)) T := by
  induction ys generalizing T g with
  | nil => simp [box_empty, Coupon.run]
  | cons y ys ih =>
    have hy : y ∉ ys := (List.nodup_cons.mp hnd).1
    have hys : ys.Nodup := (List.nodup_cons.mp hnd).2
    have hyF : y ∉ ys.toFinset := fun h => hy (List.mem_toFinset.mp h)
    rw [List.toFinset_cons, sum_box_insert E _ hyF]
    have step : ∀ c ∈ E y,
        ∑ h ∈ box ys.toFinset E (Function.update g y c), f (T \ (insert y ys.toFinset).image h) =
          ∑ h ∈ box ys.toFinset E (Function.update g y c), f (T.erase c \ ys.toFinset.image h) := by
      intro c _
      refine sum_congr rfl fun h hh => ?_
      have hyc : h y = c := by rw [(mem_box.mp hh).1 y hyF, Function.update_self]
      rw [image_insert, hyc, sdiff_insert, erase_sdiff_comm]
    rw [sum_congr rfl step]
    simp only [ih hys, List.map_cons, List.prod_cons, Coupon.run, unif_p, ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, ← mul_sum]
    have hc : ((E y).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hE y).card_pos).ne'
    field_simp

/-- Average form of `box_run`. -/
theorem box_avg (f : Finset C → ℝ) (E : V → Finset C) (hE : ∀ y, (E y).Nonempty)
    (ys : List V) (hnd : ys.Nodup) (T : Finset C) (g : V → C) :
    (∑ h ∈ box ys.toFinset E g, f (T \ ys.toFinset.image h)) /
        ∏ y ∈ ys.toFinset, ((E y).card : ℝ) =
      Coupon.run f (ys.map fun y => unif (E y) (hE y)) T := by
  have hne : ∏ y ∈ ys.toFinset, ((E y).card : ℝ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun y _ => (Nat.cast_pos.mpr (hE y).card_pos).ne'
  rw [box_run f E hE ys hnd T g, ← List.prod_toFinset _ hnd, mul_div_cancel_left₀ _ hne]

end Box

/-! ### Expectation after an experiment -/

section Expect
variable {Ω : Type*} [Fintype Ω]

/-- Expectation, from the start `ω`, of `Φ` after the experiment. -/
def expect (X : Experiment Ω) (Φ : Ω → ℝ) (ω : Ω) : ℝ := ∑ ω', X.P ω ω' * Φ ω'

lemma hit_eq_expect (X : Experiment Ω) (E : Ω → Prop) (ω : Ω) :
    X.hit E ω = expect X (fun ω' => ind (E ω')) ω := rfl

end Expect

/-! ### The list-colouring redraw of `Independent44` -/

section Redraw
open Independent44
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (m : ℕ)
  {A : Finset V}

/-- Effective lists are nonempty: they contain the old colour. -/
lemma eff_nonempty (s : LState G L) (y : V) : (eff L m s y).Nonempty := by
  unfold eff
  split_ifs
  · exact singleton_nonempty _
  · exact ⟨_, mem_act_self L s y⟩

/-- **Explicit random assignment.**  The expectation after the redraw of a function of the new
assignment is its uniform average over the box of the effective lists. -/
theorem expect_eq_box (hA : Indep G A) (s : LState G L) (Φ : (V → C) → ℝ) :
    expect (experiment L A m) (fun t => Φ t.1.val) s =
      (∑ h ∈ box A (eff L m s) s.1.val, Φ h) / ∏ y ∈ A, ((eff L m s y).card : ℝ) := by
  have hP : ∀ t, (experiment L A m).P s t =
      ind ((∀ v ∉ A, t.1.val v = s.1.val v) ∧ ∀ y ∈ A, t.1.val y ∈ eff L m s y) /
        ∏ y ∈ A, ((eff L m s y).card : ℝ) := by
    intro t
    rw [P_eq L m hA, lab_eq_iff L hA m s t, prod_coe_sort A (fun y => ((eff L m s y).card : ℝ))]
  unfold expect
  simp only [hP, div_mul_eq_mul_div, ← sum_div]
  congr 1
  simp only [ind, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_bij (fun t _ => t.1.val) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_box.mpr (mem_filter.mp ht).2
  · intro t₁ _ t₂ _ h
    exact Subtype.ext (Subtype.ext h)
  · intro h hh
    obtain ⟨hoff, hin⟩ := mem_box.mp hh
    have hu : (glue L m hA s (fun y => ⟨h y.1, hin y.1 y.2⟩)).1.val = h := funext fun v => by
      change glueFun L m s (fun y => ⟨h y.1, hin y.1 y.2⟩) v = h v
      by_cases hv : v ∈ A
      · rw [glueFun_on L m s _ hv]
      · rw [glueFun_off L m s _ hv, hoff v hv]
    refine ⟨glue L m hA s (fun y => ⟨h y.1, hin y.1 y.2⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩, hu⟩
    rw [hu]
    exact ⟨hoff, hin⟩
  · intro t _
    rfl

/-- **Exact expectation equality.**  For an enumeration `ys` of `A` without repetition, the
expectation after the redraw of `f` of the prescribed colour set `S` with all outputs on `A`
removed is the coupon run of the uniform draws on the effective lists. -/
theorem expect_run (hA : Indep G A) (s : LState G L) (ys : List V) (hnd : ys.Nodup)
    (hys : ys.toFinset = A) (S : Finset C) (f : Finset C → ℝ) :
    expect (experiment L A m) (fun t => f (S \ A.image t.1.val)) s =
      Coupon.run f (ys.map fun y => unif (eff L m s y) (eff_nonempty L m s y)) S := by
  subst hys
  rw [expect_eq_box L m hA s (fun h => f (S \ ys.toFinset.image h))]
  exact box_avg f (eff L m s) (eff_nonempty L m s) ys hnd S s.1.val

/-- The hit probability of `|S \ outputs| ≤ r` is the coupon run of `Coupon.small r`. -/
theorem hit_small_run (hA : Indep G A) (s : LState G L) (ys : List V) (hnd : ys.Nodup)
    (hys : ys.toFinset = A) (S : Finset C) (r : ℝ) :
    (experiment L A m).hit (fun t => ((S \ A.image t.1.val).card : ℝ) ≤ r) s =
      Coupon.run (Coupon.small r) (ys.map fun y => unif (eff L m s y) (eff_nonempty L m s y))
        S := by
  rw [← expect_run L m hA s ys hnd hys S (Coupon.small r), hit_eq_expect]
  unfold expect
  refine sum_congr rfl fun t _ => ?_
  congr 1

/-- **Window bound for the redraw.**  Atom: a colour of `S` in an effective list forces at least
two colours there.  Cost: `|A| + 2 ∑_{y ∈ A} 1/|eff y| ≤ |S| a`.  Size: `0.49 ℓ ≤ |S| e^{-a}`.
Then at most `0.30 ℓ` colours of `S` survive with probability at most `e^{-ℓ/30}`. -/
theorem window (hA : Indep G A) (s : LState G L) (ys : List V) (hnd : ys.Nodup)
    (hys : ys.toFinset = A) (S : Finset C) (a : ℝ) {ℓ : ℝ} (hl : 0 ≤ ℓ)
    (hatom : ∀ y ∈ A, ∀ i ∈ S, i ∈ eff L m s y → 2 ≤ (eff L m s y).card)
    (hc : (A.card : ℝ) + 2 * ∑ y ∈ A, 1 / ((eff L m s y).card : ℝ) ≤ S.card * a)
    (hsize : 49 / 100 * ℓ ≤ S.card * exp (-a)) :
    (experiment L A m).hit (fun t => ((S \ A.image t.1.val).card : ℝ) ≤ 30 / 100 * ℓ) s ≤
      exp (-ℓ / 30) := by
  rw [hit_small_run L m hA s ys hnd hys S]
  refine Coupon.window_of_rows _ S a hl ?_ ?_ hsize
  · intro q hq i hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact unif_atom_half _ _
      (hatom y (hys ▸ List.mem_toFinset.mpr hy) i hi)
  · rw [List.length_map, collision_unif, ← List.sum_toFinset _ hnd,
      ← List.toFinset_card_of_nodup hnd, hys]
    exact hc

/-- `window` with the enumeration `A.toList`. -/
theorem window_toList (hA : Indep G A) (s : LState G L) (S : Finset C) (a : ℝ) {ℓ : ℝ}
    (hl : 0 ≤ ℓ)
    (hatom : ∀ y ∈ A, ∀ i ∈ S, i ∈ eff L m s y → 2 ≤ (eff L m s y).card)
    (hc : (A.card : ℝ) + 2 * ∑ y ∈ A, 1 / ((eff L m s y).card : ℝ) ≤ S.card * a)
    (hsize : 49 / 100 * ℓ ≤ S.card * exp (-a)) :
    (experiment L A m).hit (fun t => ((S \ A.image t.1.val).card : ℝ) ≤ 30 / 100 * ℓ) s ≤
      exp (-ℓ / 30) :=
  window L m hA s A.toList A.nodup_toList A.toList_toFinset S a hl hatom hc hsize

end Redraw

end Draw44

#print axioms Draw44.unif
#print axioms Draw44.unif_atom
#print axioms Draw44.unif_atom_half
#print axioms Draw44.unif_sq
#print axioms Draw44.collision_unif
#print axioms Draw44.box_run
#print axioms Draw44.box_avg
#print axioms Draw44.expect_eq_box
#print axioms Draw44.expect_run
#print axioms Draw44.hit_small_run
#print axioms Draw44.window
#print axioms Draw44.window_toList
