module
public import Joint133
public import Symmetric133

@[expose] public section

/-! The return-weighted characteristic function of the standardized
symmetric counts is an exact finite Fourier sum. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000

variable {C V : Type} [Fintype C] [Fintype V] {d m : ℕ}

theorem sym_total133 (N : C → Finset C) (M : ℝ) (f : V → marked118 C d) (b : reps118 N) :
    sym133 N M f b =
      (∑ v, symmetricStep133 N M (f v) b) / Real.sqrt (Fintype.card V) := by
  have he : 2*((d:ℝ)/M * Fintype.card V) = (Fintype.card V:ℝ)*(2*(d:ℝ)/M) := by ring
  dsimp only [sym133]
  rw [total_step133,div_div,he,Real.sqrt_mul (Nat.cast_nonneg _),
    mul_comm (Real.sqrt (Fintype.card V))]

theorem sym_wave133 (N : C → Finset C) (M : ℝ) (f : V → marked118 C d)
    (t : reps118 N → ℝ) :
    (∑ b, t b * sym133 N M f b) =
      ∑ v, wave133 N M (f v) (fun b => t b / Real.sqrt (Fintype.card V)) := by
  simp only [sym_total133,wave_sum133]

theorem joint133 (hm : Fintype.card V*d < m) (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) (t : reps118 N → ℝ) :
    (∑ f : V → marked118 C d, if returns118 N f then
      (iid118 μ f:ℂ) * Complex.exp (Complex.I * ↑(∑ b, t b * sym133 N M f b)) else 0) =
    (∑ a : reps118 N → Fin m,
      polynomial119 N (fun p => (μ p:ℂ) * Complex.exp (Complex.I *
        ↑(wave133 N M p (fun b => t b / Real.sqrt (Fintype.card V)))))
        (fun b => root119 m (a b)) ^ Fintype.card V) /
      (m:ℂ)^Fintype.card (reps118 N) := by
  rw [←fourier133 hm]
  simp only [sym_wave133,Complex.ofReal_sum]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.sym_total133
#print axioms PaperB.Overlap107.sym_wave133
#print axioms PaperB.Overlap107.joint133
