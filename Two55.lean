module
public import Vacant55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

namespace Cube
variable {S : Finset V} {x : V} (a : V → ℝ) (F : Finset V → ℝ)

def pair (S : Finset V) :=
  avg a (fun I => avg a (fun J => (F I-F J)^2) S) S

omit [Fintype V] in
theorem copies (S : Finset V) :
    pair a F S = 2 * var a F S := by
  have t (I : Finset V) :
      avg a (fun J => (F I - F J)^2) S =
      F I^2 * Z a S - (2 * F I) * avg a F S + avg a (fun J => F J^2) S := by
    unfold Z avg
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  unfold pair
  simp_rw [t]
  have hh : avg a (fun I => F I^2 * Z a S - (2 * F I)*avg a F S + avg a (fun J => F J^2) S) S =
      avg a (fun I => F I^2) S * Z a S - 2 * avg a F S * avg a F S +
        Z a S * avg a (fun I => F I^2) S := by
    let z := Z a S
    let f := avg a F S
    let g := avg a (fun I => F I^2) S
    change (∑ I ∈ S.powerset, mass a I * (F I^2 * z - 2*F I*f + g)) =
      (∑ I ∈ S.powerset, mass a I * F I^2) * z - 2*(∑ I ∈ S.powerset, mass a I * F I) * f +
      (∑ I ∈ S.powerset, mass a I * 1)*g
    rw [sum_mul,mul_sum,sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh,var]
  ring

omit [Fintype V] in
lemma bound (ha : ∀ x, 0 ≤ a x) (S : Finset V) :
    pair a F S / Z a S ≤ 2 * D a F S := by
  rw [copies, div_le_iff₀ (zero_lt_one.trans_le (normalization a ha S))]
  linarith only [variance a F ha S]

end Cube
end Rows55
