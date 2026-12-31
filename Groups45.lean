module
public import Failure44

@[expose] public section

/-! # Reassembling disjoint branch experiments

If the union of a disjoint family of site sets is independent, a redraw on
the whole union is exactly a product of redraws on the individual sets.
The product factors below retain the complete initial state away from their
own branch. This makes their laws the same ones as in the child predictions.
-/
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
open scoped Classical
open Finset
open Rare44 (ind ind_pos ind_neg)
open PaperB Independent44 Clipped44
namespace Groups45

variable {V C J : Type*} [Fintype V] [Fintype C] [Fintype J] {G : Network V}
  (L : V → Finset C) (m : ℕ) (Y : J → Finset V) (s : LState G L)

/-- Child states agree with the base state outside their own set as well
    as at sites where the redraw is skipped. -/
abbrev Child (j : J) := {t : LState G L // lab L (Y j) m t = lab L (Y j) m s}

/-- The distribution of an individual branch. -/
def μ (j : J) (_ : Child L m Y s j) : ℝ := (Fintype.card (Child L m Y s j) : ℝ)⁻¹

theorem μ_nonneg (j : J) (x : Child L m Y s j) : 0 ≤ μ L m Y s j x :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem μ_sum (j : J) : ∑ x, μ L m Y s j x = 1 := by
  have h : (Fintype.card (Child L m Y s j) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨s, rfl⟩⟩)).ne'
  rw [show μ L m Y s j = fun _ => (Fintype.card (Child L m Y s j) : ℝ)⁻¹ from rfl,
    sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

theorem child_subset (j : J) : Y j ⊆ univ.biUnion Y :=
  fun _ hx => mem_biUnion.mpr ⟨j, mem_univ _, hx⟩

variable (hu : Indep G (univ.biUnion Y))

include hu in
theorem child_indep (j : J) : Indep G (Y j) :=
  fun y hy z hz hz' => hu y (child_subset Y j hy) z hz (child_subset Y j hz')

/-- Glue effective-list choices from all children into the base state. -/
def assembled (ω : ∀ j, Child L m Y s j) :
    {t : LState G L // lab L (univ.biUnion Y) m t = lab L (univ.biUnion Y) m s} :=
  (fibreEquiv L m hu s).symm fun y =>
    fibreEquiv L m (child_indep Y hu (groupOf Y y)) s (ω (groupOf Y y))
      ⟨y.1, groupOf_mem Y y⟩

def assemble (ω : ∀ j, Child L m Y s j) : LState G L := (assembled L m Y s hu ω).1

theorem assemble_lab (ω : ∀ j, Child L m Y s j) :
    lab L (univ.biUnion Y) m (assemble L m Y s hu ω) = lab L (univ.biUnion Y) m s :=
  (assembled L m Y s hu ω).2

theorem assemble_off (ω : ∀ j, Child L m Y s j) {v : V} (hv : v ∉ univ.biUnion Y) :
    (assemble L m Y s hu ω).1.val v = s.1.val v :=
  ((lab_eq_iff L hu m s _).mp (assemble_lab L m Y s hu ω)).1 v hv

/-- Restrict the combined redraw to one branch, restoring the starting
    values for all other branches. -/
def separate (t : {t : LState G L // lab L (univ.biUnion Y) m t = lab L (univ.biUnion Y) m s})
    (j : J) : Child L m Y s j :=
  (fibreEquiv L m (child_indep Y hu j) s).symm fun y =>
    fibreEquiv L m hu s t ⟨y.1, child_subset Y j y.2⟩

theorem separate_on
    (t : {t : LState G L // lab L (univ.biUnion Y) m t = lab L (univ.biUnion Y) m s})
    (j : J) {v : V} (hv : v ∈ Y j) :
    (separate L m Y s hu t j).1.1.val v = t.1.1.val v := by
  exact glueFun_on L m s (A:=Y j)
    (fun y => fibreEquiv L m hu s t ⟨y.1, child_subset Y j y.2⟩) hv

variable (hd : Pairwise fun j k => Disjoint (Y j) (Y k))
include hd

theorem assemble_on (ω : ∀ j, Child L m Y s j) (j : J) {v : V} (hv : v ∈ Y j) :
    (assemble L m Y s hu ω).1.val v = (ω j).1.1.val v := by
  let y : ↥(univ.biUnion Y) := ⟨v, child_subset Y j hv⟩
  have hg : groupOf Y y = j := (groupOf_eq Y hd y j).mpr hv
  calc
    _ = (ω (groupOf Y y)).1.1.val v := by
      exact glueFun_on L m s (A:=univ.biUnion Y)
        (fun w => fibreEquiv L m (child_indep Y hu (groupOf Y w)) s (ω (groupOf Y w))
          ⟨w.1, groupOf_mem Y w⟩) y.2
    _ = _ := by rw [hg]

/-- The redraw on the union is equivalent to the entire product of branch redraws. -/
def branches (hd : Pairwise fun j k => Disjoint (Y j) (Y k)) :
    {t : LState G L // lab L (univ.biUnion Y) m t = lab L (univ.biUnion Y) m s} ≃
    ∀ j, Child L m Y s j where
  toFun := separate L m Y s hu
  invFun := assembled L m Y s hu
  left_inv t := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    funext v
    change (assemble L m Y s hu (separate L m Y s hu t)).1.val v = t.1.1.val v
    by_cases hv : v ∈ univ.biUnion Y
    · obtain ⟨j, _, hj⟩ := mem_biUnion.mp hv
      rw [assemble_on L m Y s hu hd _ j hj, separate_on L m Y s hu _ j hj]
    · rw [assemble_off L m Y s hu _ hv]
      exact (((lab_eq_iff L hu m s _).mp t.2).1 _ hv).symm
  right_inv ω := by
    funext j
    let x := separate L m Y s hu (assembled L m Y s hu ω) j
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    funext v
    change x.1.1.val v = (ω j).1.1.val v
    by_cases hv : v ∈ Y j
    · exact (separate_on L m Y s hu (assembled L m Y s hu ω) j hv).trans
        (assemble_on L m Y s hu hd ω j hv)
    · rw [((lab_eq_iff L (child_indep Y hu j) m s _).mp x.2).1 _ hv,
          ((lab_eq_iff L (child_indep Y hu j) m s _).mp (ω j).2).1 _ hv]

theorem assemble_local (ω : ∀ j, Child L m Y s j) (j : J) {v : V}
    (hv : v ∈ univ.biUnion Y → v ∈ Y j) :
    (assemble L m Y s hu ω).1.val v = (ω j).1.1.val v := by
  by_cases hy : v ∈ univ.biUnion Y
  · exact assemble_on L m Y s hu hd ω j (hv hy)
  · rw [assemble_off L m Y s hu _ hy]
    exact (((lab_eq_iff L (child_indep Y hu j) m s _).mp (ω j).2).1 _
      (fun h => hy (child_subset Y j h))).symm

/-- If a site sees no other branch, its available list is determined by this child. -/
theorem act_eq_child (ω : ∀ j, Child L m Y s j) (j : J) (g : V)
    (hn : ∀ v ∈ G.nb g, v ∈ univ.biUnion Y → v ∈ Y j) :
    act L (assemble L m Y s hu ω) g = act L (ω j).1 g := by
  ext c
  simp only [act, mem_filter]
  refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun hv => ?_
  rw [assemble_local L m Y s hu hd ω j (hn _ hv)]

omit hd

/-- The probability kernel of any finite uniform redraw is the uniform sum on its fibre. -/
theorem uniform_expect {Ω β : Type*} [Fintype Ω] (l : Ω → β) (a : Ω) [F : Fintype {t : Ω // l t = l a}] (f : Ω → ℝ) :
    Draw44.expect (Fibre44.redraw l) f a =
      ∑ x : {t : Ω // l t = l a}, (Fintype.card {t : Ω // l t = l a} : ℝ)⁻¹ * f x.1 := by
  let N := (Fintype.card {t : Ω // l t = l a} : ℝ)
  have hs : Fibre44.size l a = N := by
    unfold N Fibre44.size Rare44.mass
    rw [Fintype.card_subtype]
    simp only [Rare44.ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have he (t : Ω) : (Fibre44.redraw l).P a t * f t =
      if l t = l a then N⁻¹ * f t else 0 := by
    rw [Fibre44.redraw_P, hs]
    by_cases h : l t = l a <;> simp [Rare44.ind, h]
  rw [Draw44.expect, sum_congr rfl fun t _ => he t, ← sum_filter]
  exact sum_subtype (p:=fun t => l t = l a) _ (by simp) (fun t => N⁻¹ * f t)

theorem child_expect (j : J) (f : LState G L → ℝ) :
    Draw44.expect (experiment L (Y j) m) f s = ∑ x, μ L m Y s j x * f x.1 :=
  uniform_expect (lab L (Y j) m) s f

theorem child_hit (j : J) (P : LState G L → Prop) :
    (experiment L (Y j) m).hit P s = ∑ x, μ L m Y s j x * ind (P x.1) :=
  child_expect L m Y s j (fun t => ind (P t))

include hd hu

/-- Equality for any observable of the full state, including ones that use several branches. -/
theorem expect_product (f : LState G L → ℝ) :
    Draw44.expect (experiment L (univ.biUnion Y) m) f s =
      ∑ ω, prodP (μ L m Y s) ω * f (assemble L m Y s hu ω) := by
  let U := univ.biUnion Y
  let e := branches L m Y s hu hd
  refine (uniform_expect (lab L U m) s f).trans ?_
  refine (e.symm.sum_comp (fun x => (Fintype.card {t : LState G L // lab L U m t = lab L U m s} : ℝ)⁻¹ * f x.1)).symm.trans ?_
  refine sum_congr rfl fun ω _ => ?_
  have hsize : Fintype.card {t : LState G L // lab L U m t = lab L U m s} =
      ∏ j, Fintype.card (Child L m Y s j) :=
    (Fintype.card_congr e).trans (Fintype.card_pi)
  change (Fintype.card {t : LState G L // lab L U m t = lab L U m s} : ℝ)⁻¹ *
        f (assemble L m Y s hu ω) = _
  rw [hsize, Nat.cast_prod, prodP]
  simp only [μ, prod_inv_distrib]

theorem hit_product (P : LState G L → Prop) :
    (experiment L (univ.biUnion Y) m).hit P s =
      ∑ ω, prodP (μ L m Y s) ω * ind (P (assemble L m Y s hu ω)) :=
  expect_product L m Y s hu hd (fun t => ind (P t))

end Groups45

#print axioms Groups45.branches
#print axioms Groups45.act_eq_child
#print axioms Groups45.child_hit
#print axioms Groups45.expect_product
#print axioms Groups45.hit_product
