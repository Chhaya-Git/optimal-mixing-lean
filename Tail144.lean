module
public import Defs144

@[expose] public section

/-! The expected number of small classes costs at most the summed variance divided by the squared class deficit. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant Results110
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} {K : ℝ}

theorem deficit144 (hd : 0 < d) (i : Fin q) (s : G.State (Fin q)) :
    (Fintype.card V:ℝ)^2 * short144 d i s ≤
      (d:ℝ)^2*(size144 i s - (Fintype.card V:ℝ)/q)^2 := by
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  unfold short144
  split
  · rename_i h
    rw [mul_one,←mul_pow,←neg_sq ((d:ℝ)*_)]
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
    rw [sub_mul,one_mul,div_mul_eq_mul_div] at h
    rw [mul_sub,←mul_div_assoc]
    linarith only [h]
  · rw [mul_zero]
    positivity

theorem cheby144 (hn : 0 < Fintype.card V) (hd : 0 < d) (i : Fin q)
    (hc : mass G.uniform (fun s => size144 i s - (Fintype.card V:ℝ)/q) ≤
      2*10^10 * ((Fintype.card V:ℝ)/q)) :
    Fintype.card V * tot G.uniform (short144 d i) ≤ 2*10^10 * (d:ℝ)^2 / q := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < Fintype.card V)
  rw [←mul_assoc,←sq]
  refine le_trans (b := (d:ℝ)^2 * mass G.uniform
    (fun s => size144 i s - (Fintype.card V:ℝ)/q)) ?_ ?_
  · unfold mass tot
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro s _
    rw [mul_left_comm,mul_left_comm ((d:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (deficit144 hd i s) (G.uniform_pos _).le
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg (d:ℝ))).trans_eq (by ring)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.deficit144
#print axioms PaperB.Overlap107.cheby144
