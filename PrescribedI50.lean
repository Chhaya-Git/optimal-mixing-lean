module
public import ExtraI50

@[expose] public section

/-! Joint inclusion of any prescribed edge set up to a quarter of nd. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace PrescribedI50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open ExtraI50 EnsembleY50

theorem power (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hm : 4*F.card ≤ Fintype.card V*d) :
    uniform d (contains F) ≤ (4*(d:ℝ)/Fintype.card V)^F.card := by
  by_cases hF : F ⊆ GraphY50.all V
  · induction F using Finset.induction_on with
    | empty =>
      rw [uniform,card_empty,pow_zero]
      have hf : (ensemble V d).filter (contains ∅) = ensemble V d :=
        filter_true_of_mem fun G _ => empty_subset _
      rw [hf]
      exact div_self_le_one _
    | @insert e F he ih =>
      obtain ⟨hu,hF⟩ := insert_subset_iff.mp hF
      have hw := (ends hu).1
      rw [card_insert_of_notMem he] at hm ⊢
      have hm' : 4*F.card ≤ Fintype.card V*d := by omega
      rw [hw,pow_succ']
      have ht := step (a:=e.1) (b:=e.2) (by rwa [← hw] : key e.1 e.2 ∉ F) hd hn hm'
      exact ht.trans (mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num))
        (Nat.cast_nonneg _)) (ih hm' hF) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity))
  have hf : (ensemble V d).filter (contains F) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun G h => hF
      (Subset.trans (mem_filter.mp h).2 (encode_sub G))
  rw [uniform,hf,card_empty,Nat.cast_zero,zero_div]
  positivity

end PrescribedI50
#print axioms PrescribedI50.power
