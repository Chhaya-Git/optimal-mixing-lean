module
public import Law134

@[expose] public section

/-! The characteristic functions and tests of the normalized laws match the weighted sums. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open MeasureTheory Filter
variable {ν : ProbabilityMeasure (space134 N)}

theorem atoms_char134 (hm : Law μ)
    (h : 0 < factor133 N d (Fintype.card V) M * returnMass119 V N μ)
    (t : reps118 N → ℝ) :
    charFun (law134 V N M μ : Measure (space134 N)) (vector134 t) =
      ((factor133 N d (Fintype.card V) M:ℂ) * transform133 V N M μ t) /
        ↑(factor133 N d (Fintype.card V) M * returnMass119 V N μ) := by
  have hw := weights_total134 V N M μ
  have hs := h.trans_eq hw.symm
  rw [char_int134,law134,atoms_complex134 (weights_nn134 hm) hs,hw,←weights_char134 V]
  rfl

theorem atoms_test134 (hm : Law μ)
    (h : 0 < factor133 N d (Fintype.card V) M * returnMass119 V N μ)
    (g : (reps118 N → ℝ) → ℝ) :
    (factor133 N d (Fintype.card V) M * returnMass119 V N μ) *
      (∫ z, g (fun b => z b) ∂(law134 V N M μ : Measure (space134 N))) =
      sample133 V N M μ g := by
  have hw := weights_total134 V N M μ
  have hs := h.trans_eq hw.symm
  rw [law134,atoms_int134 (weights_nn134 hm) hs,hw,mul_div_cancel₀ _ h.ne']
  exact weights_test134 V N M μ g

theorem char_eq134 (hm : Law μ) {n : ℕ} (hn : 0 < mass133 N M μ n) (t : reps118 N → ℝ) :
    charFun (law134 (Fin n) N M μ : Measure (space134 N)) (vector134 t) =
      characteristic133 N M μ t n / (mass133 N M μ n:ℂ) := by
  have h := atoms_char134 (V:=Fin n) (N:=N) (M:=M) hm
    (by rw [Fintype.card_fin]; exact hn) t
  rw [Fintype.card_fin] at h
  exact h

theorem test_eq134 (hm : Law μ) {n : ℕ} (hn : 0 < mass133 N M μ n) (L : ℝ) :
    mass133 N M μ n * (∫ z, test133 L (fun b => z b)
      ∂(law134 (Fin n) N M μ : Measure (space134 N))) =
        sample133 (Fin n) N M μ (test133 L) := by
  have h := atoms_test134 (V:=Fin n) (N:=N) (M:=M) hm
    (by rw [Fintype.card_fin]; exact hn) (test133 L)
  rw [Fintype.card_fin] at h
  exact h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.atoms_char134
#print axioms PaperB.Overlap107.atoms_test134
#print axioms PaperB.Overlap107.char_eq134
#print axioms PaperB.Overlap107.test_eq134
