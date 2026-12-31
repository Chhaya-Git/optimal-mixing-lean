module
public import EnsembleY50

@[expose] public section

/-! Conditioning on regularity in the independent-edge model.
The comparison holds for every graph event. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace ConditionY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 SliceY50 PatternY50 EnsembleY50 EdgesT50

lemma law (p : ℝ) (Q : Network V → Prop) :
    ExposeT50.prob p (fun s => Q (graph s)) =
      ∑ D ∈ (GraphY50.all V).powerset.filter (fun D => Q (graphOf D)),
        weight p (GraphY50.all V).card D.card := by
  rw [LawY50.law,sum_filter]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : Q (graphOf D) <;> simp [ind,h]

lemma weighted (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : Fintype.card V*d = 2*m)
    (Q : Network V → Prop) :
    ((ensemble V d).filter Q).card * weight p (GraphY50.all V).card m ≤
      ExposeT50.prob p (fun s => Q (graph s)) := by
  rw [law,EnsembleY50.count,← LayerY50.weighted hm (filter_subset _ _) p]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => ?_)
  · intro D hD
    obtain ⟨hr,hq⟩ := mem_filter.mp hD
    exact mem_filter.mpr ⟨mem_powerset.mpr (SliceY50.mem.mp hr).1,hq⟩
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

lemma covers (Q : Network V → Prop) (h : ∀ G ∈ ensemble V d, Q G) :
    (ensemble V d).filter Q = ensemble V d := filter_true_of_mem h

lemma probability (hd : 16 ≤ d) (hn : d < Fintype.card V) (hm : Fintype.card V*d = 2*m) :
    exp (-(3*Fintype.card V*log d)) ≤ ExposeT50.prob ((d:ℝ)/Fintype.card V)
      (fun s : Sample V => ∀ v, ((graph s).nb v).card = d) := by
  have hn' : 0 < Fintype.card V := by omega
  have hp : (d:ℝ)/Fintype.card V ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hn.le)
  let Q : Network V → Prop := fun G => ∀ v, (G.nb v).card = d
  have ht := weighted (by positivity) hp hm Q
  rw [covers Q (fun _ h => EnsembleY50.mem.mp h),EnsembleY50.card] at ht
  exact (RegularityY50.lower hd hn hm).trans ht

theorem transfer (hd : 16 ≤ d) (hn : d < Fintype.card V)
    (hm : Even (Fintype.card V*d)) (Q : Network V → Prop) :
    EnsembleY50.uniform d Q ≤ exp (3*Fintype.card V*log d) *
      ExposeT50.prob ((d:ℝ)/Fintype.card V) (fun s => Q (graph s)) := by
  obtain ⟨m,hm⟩ := hm
  rw [← two_mul] at hm
  have hn' : 0 < Fintype.card V := by omega
  have hp : (d:ℝ)/Fintype.card V ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hn.le)
  have ht := weighted (by positivity) hp hm Q
  have hl := RegularityY50.lower hd hn hm
  rw [← EnsembleY50.card] at hl
  apply le_of_mul_le_mul_left _ (exp_pos (-(3*Fintype.card V*log d)))
  rw [← mul_assoc (exp _) (exp _),← exp_add,neg_add_cancel,exp_zero,one_mul,
    EnsembleY50.uniform,← mul_div_assoc,div_le_iff₀ (EnsembleY50.positive hd hn hm)]
  exact le_trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
    (by linarith only
      [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (ensemble V d).card)])

end ConditionY50
#print axioms ConditionY50.probability
#print axioms ConditionY50.transfer
