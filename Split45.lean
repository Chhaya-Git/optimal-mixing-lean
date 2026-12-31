module
public import Failure44

@[expose] public section

/-! # Split45: redrawing two disjoint parts of an independent set in sequence

`split_expect`: the redraw at `A ∪ D` equals the redraw at `D` followed by the redraw at `A`,
for disjoint `A`, `D` with `A ∪ D` independent.  The intermediate state is the splice of the
final state on `D` into the initial state. -/

open scoped Classical
noncomputable section
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind ind_pos ind_neg ind_nonneg)

namespace Split45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (m : ℕ)

lemma indep_mono {A B : Finset V} (h : Indep G B) (hAB : A ⊆ B) : Indep G A :=
  fun y hy z hz hzA => h y (hAB hy) z hz (hAB hzA)

/-- Kernel of the redraw in Finset form. -/
lemma P_form {A : Finset V} (hA : Indep G A) (s t : LState G L) :
    (experiment L A m).P s t =
      ind ((∀ v ∉ A, t.1.val v = s.1.val v) ∧ ∀ y ∈ A, t.1.val y ∈ eff L m s y) /
        ∏ y ∈ A, ((eff L m s y).card : ℝ) := by
  rw [P_eq L m hA, lab_eq_iff L hA m s t, Finset.prod_coe_sort A (fun y => ((eff L m s y).card : ℝ))]

lemma glue_val {A : Finset V} (hA : Indep G A) (s : LState G L)
    (f : ∀ y : ↥A, ↥(eff L m s y.1)) (v : V) :
    (glue L m hA s f).1.val v = glueFun L m s f v := rfl

/-- Changing the state on `D` does not change the effective lists on `A`. -/
lemma eff_congr {A D : Finset V} (hI : Indep G (A ∪ D)) (hd : Disjoint A D)
    {s t : LState G L} (h : ∀ v ∉ D, t.1.val v = s.1.val v) {y : V} (hy : y ∈ A) :
    eff L m t y = eff L m s y := by
  have hact : act L t y = act L s y := by
    ext a
    simp only [act, mem_filter]
    refine and_congr_right fun _ => forall_congr' fun z => forall_congr' fun hz => ?_
    have hz' : z ∉ A ∪ D := hI y (mem_union_left _ hy) z hz
    rw [h z fun hzD => hz' (mem_union_right _ hzD)]
  have hyD : y ∉ D := disjoint_left.mp hd hy
  unfold eff skip
  rw [hact, h y hyD]

lemma prod_pos (A : Finset V) (s : LState G L) : 0 < ∏ y ∈ A, ((eff L m s y).card : ℝ) := by
  refine Finset.prod_pos fun y _ => ?_
  exact_mod_cast card_pos.mpr ⟨s.1.val y, by
    unfold eff
    split_ifs
    · exact mem_singleton_self _
    · exact mem_act_self L s y⟩

/-- **Kernel composition.** -/
theorem split_P {A D : Finset V} (hI : Indep G (A ∪ D)) (hd : Disjoint A D)
    (s u : LState G L) :
    (experiment L (A ∪ D) m).P s u =
      ∑ t, (experiment L D m).P s t * (experiment L A m).P t u := by
  have hA : Indep G A := indep_mono hI subset_union_left
  have hD : Indep G D := indep_mono hI subset_union_right
  simp only [P_form L m hI, P_form L m hA, P_form L m hD]
  by_cases hu : (∀ v ∉ A ∪ D, u.1.val v = s.1.val v) ∧ ∀ y ∈ A ∪ D, u.1.val y ∈ eff L m s y
  · -- the splice of `u` on `D` into `s`
    obtain ⟨t0, ht0⟩ : ∃ t0 : LState G L,
        ∀ v, t0.1.val v = if v ∈ D then u.1.val v else s.1.val v :=
      ⟨glue L m hD s (fun y => ⟨u.1.val y.1, hu.2 y.1 (mem_union_right _ y.2)⟩), fun v => by
        rw [glue_val]
        by_cases hv : v ∈ D
        · rw [glueFun_on L m s _ hv, if_pos hv]
        · rw [glueFun_off L m s _ hv, if_neg hv]⟩
    have ht0off : ∀ v ∉ D, t0.1.val v = s.1.val v := fun v hv => by rw [ht0, if_neg hv]
    rw [sum_eq_single t0]
    · have h1 : (∀ v ∉ D, t0.1.val v = s.1.val v) ∧ ∀ y ∈ D, t0.1.val y ∈ eff L m s y :=
        ⟨ht0off, fun y hy => by rw [ht0, if_pos hy]; exact hu.2 y (mem_union_right _ hy)⟩
      have h2 : (∀ v ∉ A, u.1.val v = t0.1.val v) ∧ ∀ y ∈ A, u.1.val y ∈ eff L m t0 y := by
        refine ⟨fun v hv => ?_, fun y hy => ?_⟩
        · rw [ht0]
          split_ifs with hvD
          · rfl
          · exact hu.1 v (by simp [hv, hvD])
        · rw [eff_congr L m hI hd ht0off hy]
          exact hu.2 y (mem_union_left _ hy)
      have hprod : ∏ y ∈ A, ((eff L m t0 y).card : ℝ) = ∏ y ∈ A, ((eff L m s y).card : ℝ) :=
        prod_congr rfl fun y hy => by rw [eff_congr L m hI hd ht0off hy]
      rw [ind_pos hu, ind_pos h1, ind_pos h2, hprod, prod_union hd, one_div_mul_one_div,
        mul_comm]
    · intro t _ hne
      by_cases h1 : (∀ v ∉ D, t.1.val v = s.1.val v) ∧ ∀ y ∈ D, t.1.val y ∈ eff L m s y
      · by_cases h2 : (∀ v ∉ A, u.1.val v = t.1.val v) ∧ ∀ y ∈ A, u.1.val y ∈ eff L m t y
        · exfalso
          apply hne
          apply Subtype.ext; apply Subtype.ext
          funext v
          change t.1.val v = t0.1.val v
          rw [ht0]
          split_ifs with hv
          · exact (h2.1 v (disjoint_right.mp hd hv)).symm
          · exact h1.1 v hv
        · rw [ind_neg h2, zero_div, mul_zero]
      · rw [ind_neg h1, zero_div, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · rw [ind_neg hu, zero_div]
    symm
    refine sum_eq_zero fun t _ => ?_
    by_cases h1 : (∀ v ∉ D, t.1.val v = s.1.val v) ∧ ∀ y ∈ D, t.1.val y ∈ eff L m s y
    · by_cases h2 : (∀ v ∉ A, u.1.val v = t.1.val v) ∧ ∀ y ∈ A, u.1.val y ∈ eff L m t y
      · exfalso
        apply hu
        refine ⟨fun v hv => ?_, fun y hy => ?_⟩
        · have hvA : v ∉ A := fun h => hv (mem_union_left _ h)
          have hvD : v ∉ D := fun h => hv (mem_union_right _ h)
          rw [h2.1 v hvA, h1.1 v hvD]
        · rcases mem_union.mp hy with hyA | hyD
          · rw [← eff_congr L m hI hd h1.1 hyA]
            exact h2.2 y hyA
          · rw [h2.1 y (disjoint_right.mp hd hyD)]
            exact h1.2 y hyD
      · rw [ind_neg h2, zero_div, mul_zero]
    · rw [ind_neg h1, zero_div, zero_mul]

/-- **Redraw decomposition.**  Redrawing `A ∪ D` is redrawing `D` first, then `A`. -/
theorem split_expect {A D : Finset V} (hI : Indep G (A ∪ D)) (hd : Disjoint A D)
    (s : LState G L) (f : LState G L → ℝ) :
    Draw44.expect (experiment L (A ∪ D) m) f s =
      ∑ t, (experiment L D m).P s t * Draw44.expect (experiment L A m) f t := by
  simp only [Draw44.expect, split_P L m hI hd, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Split45

#print axioms Split45.split_P
#print axioms Split45.split_expect
