module
public import ActiveZ50

@[expose] public section

/-! Single-palette estimates for both rounds of the partial-colouring test. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace TestsZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
open WindowZ50 ActiveZ50 EnsembleY50

variable (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
include H

lemma augmented : 0 < Fintype.card (Aug C d) ∧ Fintype.card (Aug C d) ≤ 4*d := by
  have hd := Nat.cast_pos.mp H.data.hd
  have hq := H.upper
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

variable (hm : Even (Fintype.card V*d))
include hm

lemma early_bound (B : Finset C) :
    uniform d (early B d ℓ : Network V → Prop) ≤ exp (-(Fintype.card V*ℓ/100)) := by
  by_cases hk : 99/100*(Fintype.card C:ℝ) ≤ B.card
  · let T := AuxZ50.tagged (Fin (d+1)) B
    have he : T.card = B.card := AuxZ50.card _ _
    have hc : 1 < T.card := by rw [he]; exact WindowZ50.many H (by linarith [H.hq])
    have hr : 0 ≤ rate d T.card (threshold ℓ) 10 (ceiling B.card (Fintype.card C) ℓ 1) := by
      rw [he]; exact NearZ50.positive H hk
    refine le_trans (LawM50.mono d ?_) ((BoundQ50.probability H.data hm
      (by norm_num : (0:ℝ) ≤ 99/100) hc (by norm_num) hr (99/100)).trans ?_)
    · exact fun _ _ h => h.2
    rw [he]
    exact exp_le_exp.mpr (BudgetZ50.early H (augmented H).1 (augmented H).2 hk (card_le_univ B))
  have hf : (ensemble V d).filter (early B d ℓ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => hk (mem_filter.mp h).2.1
  rw [uniform,hf,card_empty,Nat.cast_zero,zero_div]
  exact (exp_pos _).le

lemma late_bound (B : Finset C) :
    uniform d (late B d ℓ : Network V → Prop) ≤ exp (-(Fintype.card V*ℓ/100)) := by
  by_cases hk : (Fintype.card C:ℝ)/5 ≤ B.card
  · let T := AuxZ50.tagged (Fin (d+1)) B
    have he : T.card = B.card := AuxZ50.card _ _
    have hc : 1 < T.card := by rw [he]; exact WindowZ50.many H (by linarith [H.hq])
    have hr : 0 ≤ rate d T.card (threshold ℓ) 10 (ceiling B.card (Fintype.card C) ℓ (999/1000)) := by
      rw [he]; exact FarZ50.positive H hk
    refine le_trans (LawM50.mono d ?_) ((BoundQ50.probability H.data hm
      (by norm_num : (0:ℝ) ≤ 0) hc (by norm_num) hr (tiny ℓ)).trans ?_)
    · exact fun _ _ h => h.2
    rw [he]
    exact exp_le_exp.mpr (BudgetZ50.late H (augmented H).1 (augmented H).2 hk)
  have hf : (ensemble V d).filter (late B d ℓ) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => hk (mem_filter.mp h).2.1
  rw [uniform,hf,card_empty,Nat.cast_zero,zero_div]
  exact (exp_pos _).le

end TestsZ50
#print axioms TestsZ50.early_bound
#print axioms TestsZ50.late_bound
