module
public import Histogram115

@[expose] public section

/-! The uniform ordering of labelled ports induces the uniform
distribution over all assignments of a given histogram. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {I A : Type} [Fintype I] [Fintype A]

omit [Fintype A] in
theorem table_comp115 (f : I → A) (σ : Equiv.Perm I) :
    table115 (f ∘ σ) = table115 f := by
  funext a
  apply Fin.ext
  change hist115 (f ∘ σ) a = hist115 f a
  rw [hist115,hist115,card_filter,card_filter]
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

omit [Fintype A] in
theorem table_perm115 {f g : I → A} (h : table115 g = table115 f) :
    ∃ σ : Equiv.Perm I, f ∘ σ = g := by
  have hc (a : A) : Fintype.card {i // g i = a} = Fintype.card {i // f i = a} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact congrArg Fin.val (congrFun h a)
  let e (a : A) := Fintype.equivOfCardEq (hc a)
  let σ := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f))
  refine ⟨σ,funext fun i => ?_⟩
  exact (e (g i) ⟨i,rfl⟩).property

omit [Fintype A] in
theorem fibre115 {f g : I → A} (h : table115 g = table115 f) :
    (univ.filter fun σ : Equiv.Perm I => f ∘ σ = g).card =
    (univ.filter fun σ : Equiv.Perm I => f ∘ σ = f).card := by
  obtain ⟨τ,rfl⟩ := table_perm115 h
  rw [card_filter,card_filter]
  refine Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ fun σ => ?_
  have hh : f ∘ σ = f ∘ τ ↔ f ∘ ⇑(Equiv.mulRight τ.symm σ) = f := by
    constructor
    · intro e
      funext i
      change f (σ (τ.symm i)) = f i
      exact (congrFun e (τ.symm i)).trans (congrArg f (τ.apply_symm_apply i))
    intro e
    funext i
    have hi := congrFun e (τ i)
    change f (σ (τ.symm (τ i))) = f (τ i) at hi
    rw [τ.symm_apply_apply] at hi
    exact hi
  simp only [hh]

theorem perm_count115 (f : I → A) (E : (I → A) → Prop) :
    (univ.filter fun σ : Equiv.Perm I => E (f ∘ σ)).card =
      (univ.filter fun g : I → A => table115 g = table115 f ∧ E g).card *
      (univ.filter fun σ : Equiv.Perm I => f ∘ σ = f).card := by
  let S := univ.filter fun σ : Equiv.Perm I => E (f ∘ σ)
  let T := univ.filter fun g : I → A => table115 g = table115 f ∧ E g
  have hm : Set.MapsTo (fun σ : Equiv.Perm I => f ∘ σ) (↑S : Set _) (↑T : Set _) :=
    fun σ h => mem_filter.mpr ⟨mem_univ _,table_comp115 f σ,(mem_filter.mp h).2⟩
  have he (g) (hg : g ∈ T) :
      (S.filter fun σ : Equiv.Perm I => f ∘ σ = g).card =
      (univ.filter fun σ : Equiv.Perm I => f ∘ σ = f).card := by
    obtain ⟨_,ht,hg'⟩ := mem_filter.mp hg
    rw [←fibre115 ht]
    apply congrArg Finset.card
    ext σ
    simp only [S,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun hh => hh.symm ▸ hg'
  exact (card_eq_sum_card_fiberwise hm).trans
    ((sum_congr rfl he).trans (by rw [sum_const,smul_eq_mul]))

omit [Fintype A] in
def shuffle115 (f : I → A) (E : (I → A) → Prop) : ℝ :=
  ((univ.filter fun σ : Equiv.Perm I => E (f ∘ σ)).card : ℝ) /
    Fintype.card (Equiv.Perm I)

theorem shuffle_eq115 (f : I → A) (E : (I → A) → Prop) :
    shuffle115 f E =
      ((univ.filter fun g : I → A => table115 g = table115 f ∧ E g).card : ℝ) /
      ((univ.filter fun g : I → A => table115 g = table115 f).card : ℝ) := by
  have hm := perm_count115 f (fun _ => True)
  simp only [filter_true,card_univ,and_true] at hm
  have ht : 0 < (univ.filter fun g : I → A => table115 g = table115 f).card :=
    card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  unfold shuffle115
  rw [div_eq_div_iff (by positivity) (by positivity),perm_count115,hm]
  push_cast
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.shuffle_eq115
#print axioms PaperB.Overlap107.table_comp115
#print axioms PaperB.Overlap107.table_perm115
#print axioms PaperB.Overlap107.fibre115
#print axioms PaperB.Overlap107.perm_count115
