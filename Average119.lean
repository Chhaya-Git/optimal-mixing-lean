module
public import Piece119

@[expose] public section

/-! Uniform finite estimate for a normalized Fourier sum. The exponent counts the number of unordered types. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {m n K : ℕ} {ρ L b z : ℝ}

theorem average119 {B : Type} [Fintype B] [DecidableEq B] (hK : 0 < K)
    (hn : 0 < n) (hm : m = K*n) (hb : 0 < b)
    (he : √n ^ Fintype.card B * ρ^n ≤ L) (σ : Equiv.Perm (Fin m))
    (F : (B → Fin m) → ℝ)
    (hf : ∀ a, F a ≤ mesh119 n b a + mesh119 n b (σ ∘ a) + ρ^n)
    (hz : z ≤ (∑ a, F a) / (m:ℝ) ^ Fintype.card B) :
    √n ^ Fintype.card B * z ≤ 2 * peakCost119 K b ^ Fintype.card B + L := by
  let k := Fintype.card B
  let D := peakCost119 K b
  have hd := cost_pos119 K hb
  have ht : 0 < m := hm.symm ▸ Nat.mul_pos hK hn
  have h₁ : (∑ a, F a) ≤ (D*√n)^k + (D*√n)^k + (m:ℝ)^k*ρ^n := by
    have hh := sum_le_sum (s:=univ) (fun a _ => hf a)
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hh
    exact hh.trans (add_le_add_left
      (add_le_add (mesh_sum119 B hK hn hm hb (Equiv.refl _)) (mesh_sum119 B hK hn hm hb σ)) _)
  have hv : (n:ℝ) ≤ (m:ℝ) := by
    exact_mod_cast (show n ≤ m from hm.symm ▸ Nat.le_mul_of_pos_left n hK)
  have hu : √n ^ k * (D*√n)^k ≤ D^k * (m:ℝ)^k := by
    rw [←mul_pow,←mul_pow,mul_left_comm,←sq,sq_sqrt (by positivity : 0 ≤ (n:ℝ))]
    exact pow_le_pow_left₀ (mul_nonneg hd.le (by positivity))
      (mul_le_mul_of_nonneg_left hv hd.le) _
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (m:ℝ)^Fintype.card B)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  change √n ^ k * _ ≤ (2 * D^k + L) * (m:ℝ)^k
  linarith only [hu,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (m:ℝ)^k)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.average119
