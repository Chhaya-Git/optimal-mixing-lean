module
public import JointPort115

@[expose] public section

/-! Feasibility inequalities also at unused source labels. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {V A : Type} [Fintype V] [Nonempty V] [Fintype A] {d : ℕ}
variable (f : V → A × (Fin d → A))

theorem words_nn115 (a : A) (z : Fin d → A) : 0 ≤ words115 f a z :=
  div_nonneg ((empirical_law115 f).nn _) ((centre_law115 f).nn _)

theorem words_le115 (a : A) (z : Fin d → A) : words115 f a z ≤ 1 := by
  rcases ((centre_law115 f).nn a).eq_or_lt with h|h
  · rw [words115,←h,div_zero]
    exact zero_le_one
  have hw := words_law115 f a h
  exact (single_le_sum (f:=words115 f a) (fun _ _ => hw.nn _) (mem_univ z)).trans_eq hw.total

theorem joint_box115 : (centre115 f,words115 f) ∈ Set.Icc 0 1 := by
  have h := centre_law115 f
  exact ⟨⟨h.nn,words_nn115 f⟩,⟨fun a => (single_le_sum (f:=centre115 f)
    (fun _ _ => h.nn _) (mem_univ a)).trans_eq h.total,words_le115 f⟩⟩

theorem words_sum115 (a : A) :
    centre115 f a * (∑ z, words115 f a z) = centre115 f a := by
  rw [mul_sum]
  simp_rw [←joint_eq115,joint_sum115]

theorem words_zero115 {E : A → (Fin d → A) → Prop}
    (he : ∀ v, E (f v).1 (f v).2) (a : A) (z : Fin d → A) (hbad : ¬E a z) :
    centre115 f a * words115 f a z = 0 := by
  have hz : words115 f a z = 0 :=
    le_antisymm (le_of_not_gt (mt (words_support115 f he a z) hbad)) (words_nn115 f a z)
  rw [hz,mul_zero]

theorem words_reverse115 (he : ∀ a b,
    emp115 (ports115 f) (a,b) = emp115 (ports115 f) (b,a)) (a b : A) :
    centre115 f a * freq (words115 f a) b = centre115 f b * freq (words115 f b) a := by
  rw [←ports_eq115,←ports_eq115,he]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.joint_box115
#print axioms PaperB.Overlap107.words_sum115
#print axioms PaperB.Overlap107.words_zero115
#print axioms PaperB.Overlap107.words_reverse115
