module
public import Condition130

@[expose] public section

/-! Sequentially impose disjoint pairs under an opposite-label constraint. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {I J K A : Type} [Fintype I]

private def restrict130 (t : K × Bool ↪ I) (S : Finset K) : S × Bool ↪ I where
  toFun x := t (x.1.val, x.2)
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have he := t.injective h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun x : K × Bool => x.2) he)

private def fixed130 (e : J × Bool ≃ I) (R : A → A) (g : I → A)
    (t : K × Bool ↪ I) (S : Finset K) :=
  univ.filter fun σ : Equiv.Perm I => opp115 e R (g ∘ σ) ∧
    ∀ i ∈ S, mate115 e σ (t (i,true)) = t (i,false)

private theorem restrict_eq130 (e : J × Bool ≃ I) (R : A → A) (g : I → A)
    (t : K × Bool ↪ I) (S : Finset K) :
    conditioned130 e R g (restrict130 t S) = fixed130 e R g t S := by
  ext σ
  simp only [conditioned130, fixed130,mem_filter,mem_univ,true_and]
  exact and_congr_right fun _ => ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i.val i.property⟩

private theorem avail_mem130 (g : I → A) (t : K × Bool ↪ I) (v z : I) :
    z ∈ available130 g t v ↔ g z = g v ∧ z ∉ Set.range t := by
  simp [available130]

private theorem avail_bounds130 [Fintype K] (g : I → A) (t : K × Bool ↪ I)
    (S : Finset K) (v : I) (hv : v ∉ Set.range (restrict130 t S)) :
    let a := (available130 g (restrict130 t S) v).card
    0 < a ∧ a ≤ (univ.filter fun z => g z = g v).card ∧
      (univ.filter fun z => g z = g v).card ≤ a + 2*Fintype.card K := by
  refine ⟨card_pos.mpr ⟨v,(avail_mem130 _ _ _ _).mpr ⟨rfl,hv⟩⟩,
    card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _,((avail_mem130 _ _ _ _).mp hz).1⟩),?_⟩
  let U := available130 g (restrict130 t S) v
  let W := univ.map t
  have hsub : (univ.filter fun z => g z = g v) ⊆ U ∪ W := by
    intro z hz
    by_cases h : z ∈ Set.range (restrict130 t S)
    · obtain ⟨⟨i,b⟩,rfl⟩ := h
      exact mem_union_right _ (mem_map.mpr ⟨(i.val,b),mem_univ _,rfl⟩)
    exact mem_union_left _ ((avail_mem130 _ _ _ _).mpr ⟨(mem_filter.mp hz).2,h⟩)
  have hw : W.card = 2 * Fintype.card K := by
    simp [W,Fintype.card_prod,mul_comm]
  exact (card_le_card hsub).trans ((card_union_le U W).trans (by rw [hw]))

theorem peel130 (e : J × Bool ≃ I) {R : A → A} (hr : Function.Involutive R)
    (g : I → A) (t : K × Bool ↪ I) [Fintype K]
    (hg : ∀ i, g (t (i,false)) = R (g (t (i,true))))
    (hne : ∀ i, g (t (i,false)) ≠ g (t (i,true))) :
    ∃ f : K → ℕ, (∀ i, 0 < f i ∧ f i ≤ (univ.filter fun z => g z = g (t (i,false))).card ∧
      (univ.filter fun z => g z = g (t (i,false))).card ≤ f i + 2*Fintype.card K) ∧
    (univ.filter fun σ : Equiv.Perm I => opp115 e R (g ∘ σ)).card =
      (∏ i, f i) * (conditioned130 e R g t).card := by
  have aux (S : Finset K) : ∃ f : K → ℕ, (∀ i ∈ S, 0 < f i ∧
      f i ≤ (univ.filter fun z => g z = g (t (i,false))).card ∧
      (univ.filter fun z => g z = g (t (i,false))).card ≤ f i + 2*Fintype.card K) ∧
      (univ.filter fun σ : Equiv.Perm I => opp115 e R (g ∘ σ)).card =
        (∏ i ∈ S, f i) * (fixed130 e R g t S).card := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp [fixed130]⟩
    | @insert i S hi ih =>
      obtain ⟨f,hf,hs⟩ := ih
      have free (b : Bool) : t (i,b) ∉ Set.range (restrict130 t S) := by
        rintro ⟨⟨j,c⟩,he⟩
        have hji : j.val = i := congrArg Prod.fst (t.injective he)
        exact hi (hji ▸ j.property)
      let a := (available130 g (restrict130 t S) (t (i,false))).card
      let F (j : K) := if j = i then a else f j
      have hF (j : K) (hj : j ∈ S) : F j = f j :=
        by simp [F,show j ≠ i from fun he => hi (he ▸ hj)]
      have hFi : F i = a := by simp [F]
      refine ⟨F,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · rw [hFi]
          exact avail_bounds130 g t S _ (free false)
        rw [hF j hj]
        exact hf j hj
      have h := condition130 e hr g (restrict130 t S) (hg i) (hne i) (free true) (free false)
      rw [restrict_eq130] at h
      have hstep : ((fixed130 e R g t S).filter fun σ => mate115 e σ (t (i,true)) = t (i,false))
          = fixed130 e R g t (insert i S) := by
        ext σ
        simp [fixed130,and_left_comm,and_comm]
      rw [hstep] at h
      rw [hs,h,prod_insert hi,hFi,prod_congr rfl hF]
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  obtain ⟨f,hf,he⟩ := aux univ
  have hall : fixed130 e R g t univ = conditioned130 e R g t := by
    ext σ
    simp [fixed130,conditioned130]
  rw [hall] at he
  exact ⟨f,fun i => hf i (mem_univ _),he⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.peel130
