module
public import MassSwitch115

@[expose] public section

/-! Compare empirical product masses by marking one occurrence of a
letter and changing it into another. The injection alone suffices. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {I A : Type} [Fintype I] [Fintype A]

def typeMass115 (p : A → ℝ) (f : I → A) :=
  ∑ g ∈ univ.filter (fun g : I → A => table115 g = table115 f), ∏ j, p (g j)

def markedMass115 (p : A → ℝ) (f : I → A) (a b : A) (i : I) :=
  ∑ g : I → A, if table115 g = table115 f ∧ g i = a then (∏ j, p (g j))*p b else 0

theorem total_marked115 (p : A → ℝ) (f : I → A) (a b : A) :
    (∑ i, markedMass115 p f a b i) = typeMass115 p f * ((hist115 f a:ℝ)*p b) := by
  unfold markedMass115 typeMass115
  rw [sum_comm,sum_mul,sum_filter]
  refine sum_congr rfl fun g _ => ?_
  by_cases he : table115 g = table115 f
  · simp only [he,true_and,ite_true]
    rw [←sum_filter,sum_const,nsmul_eq_mul,←hist115,
      table_iff_hist115.mp he a]
    ring
  · simp [he]

theorem transfer_mass115 {p : A → ℝ} (hp : Law p) {f : I → A}
    {a : A} {j : I} (hf : f j = a) (b : A) (hne : a ≠ b) :
    typeMass115 p f * ((hist115 f a:ℝ)*p b) ≤
      typeMass115 p (switch115 j a b f) * (((hist115 f b:ℝ)+1)*p a) := by
  have hcnt : hist115 (switch115 j a b f) b = hist115 f b+1 := by
    simpa [hne] using switch_hist115 hf b b
  rw [←total_marked115,←Nat.cast_one (R:=ℝ),←Nat.cast_add,←hcnt,←total_marked115]
  refine sum_le_sum fun i _ => ?_
  unfold markedMass115
  conv_rhs => rw [←Equiv.sum_comp (switch115 i a b)]
  refine sum_le_sum fun g _ => ?_
  by_cases h : table115 g = table115 f ∧ g i = a
  · have hs := switch_table115 h.2 hf h.1 b
    rw [ite_eq_left h,ite_eq_left (And.intro hs (switch_here115 h.2 b))]
    exact le_of_eq (switch_prod115 p h.2 b)
  · rw [ite_eq_right h]
    exact ite_nonneg (mul_nonneg (prod_nonneg fun _ _ => hp.nn _) (hp.nn _)) le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.total_marked115
#print axioms PaperB.Overlap107.transfer_mass115
