module
public import Project118
public import SquareMoment118

@[expose] public section

/-! Normalize the one- and two-colouring central sums by the corresponding exponential rates. The same return expression handles both. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V J : Type} [Fintype V] [Fintype J] [Nonempty V] {q d : ℕ}

theorem scaled_one118 (e : J × Bool ≃ V × Fin d) (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    exp (-(Fintype.card V:ℝ)*Draw84.rate d q) *
      central118 J oneN117 (singleSet115 V d q (oneBall117 d q (window117 (Fintype.card V)))) =
    localMean118 V J oneN117 (mOne117 q) (oneμ118 d q) := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  refine projected118 e (by omega) one_sym117 (fun a h => (one_mem117 a a).mp h rfl)
    (fun _ _ h i => (one_mem117 _ _).mpr (h.1 i)) (one_exp118 hq hd)
    (mul_pos hq' hD) (reference_size117 hq hd).2 _ ?_
  intro f
  simp only [singleSet115,mem_filter,mem_univ,true_and]
  rfl

theorem scaled_two118 (e : J × Bool ≃ V × Fin d) (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    exp (-(Fintype.card V:ℝ)*(2*Draw84.rate d q)) *
      central118 J twoN117 (pairedSet115 V d q (twoBall117 d q (window117 (Fintype.card V)))) =
    localMean118 V J twoN117 (mTwo117 q) (twoμ118 d q) := by
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have hD : 0 < (q:ℝ)-1 := by linarith only [size (balanced_flat114 hq)]
  have he : log ((referenceSize117 d q)^2) - d/2*log (mTwo117 q) = 2*Draw84.rate d q := by
    rw [mTwo117,←mul_pow,log_pow,log_pow,←(reference_size117 hq hd).2]
    push_cast
    ring
  refine projected118 e (by omega) two_sym117 (fun a h => ((two_mem117 _ _).mp h).1 rfl)
    (fun _ _ h i => (two_mem117 _ _).mpr (h.1 i)) (two_exp118 hq hd)
    (mul_pos (pow_pos hq' 2) (pow_pos hD 2)) he _ ?_
  intro f
  simp only [pairedSet115,mem_filter,mem_univ,true_and]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.scaled_one118
#print axioms PaperB.Overlap107.scaled_two118
