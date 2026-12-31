module
public import Graph57

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Raise58
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Rows55 Cube
variable {S : Finset V} {a : V → ℝ}

omit [Fintype V] in
lemma at_zero (ha : ∀ y, 0 ≤ a y) (F : Finset V → ℝ) (S : Finset V) :
    Cube.avg a (fun I => (F I - F ∅)^2) S ≤
      2 * Cube.D a F S * Cube.Z a S := by
  have h : Cube.avg a (fun I => (F I - F ∅)^2) S ≤ Cube.pair a F S := by
    refine sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left ?_ (Cube.nn a ha I))
    have v := single_le_sum (f:=fun J => Cube.mass a J * (F I - F J)^2)
      (fun J _ => mul_nonneg (Cube.nn a ha J) (sq_nonneg _))
      (mem_powerset.mpr (empty_subset S))
    simp only [Cube.mass,prod_empty,one_mul] at v
    exact v
  apply h.trans
  have hp : 0 < Cube.Z a S := zero_lt_one.trans_le (normalization a ha S)
  exact (div_le_iff₀ hp).mp (Cube.bound a F ha S)

end Raise58
