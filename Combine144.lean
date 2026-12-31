module
public import Class144
public import Total144
public import Variance144
public import Tail144

@[expose] public section

/-! All class sizes are controlled with one gap estimate. Summing their tails cancels the number of colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant Results110
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} {K : ℝ}

theorem summed144 (hn : 0 < Fintype.card V) (hd : 0 < d) (hg : estimates142 d G) (hq : Q d q) :
    Fintype.card V * ∑ i : Fin q, tot G.uniform (short144 d i) ≤ 2*10^10*(d:ℝ)^2 := by
  have he := (hg.1 q hq).1
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hq.1)
  have hi (i : Fin q) : Fintype.card V * tot G.uniform (short144 d i) ≤
      2*10^10*(d:ℝ)^2/q := by
    have hu := variance144 hn hg hq (size144 i)
    rw [mean144 he] at hu
    exact cheby144 hn hd i (hu.trans (mul_le_mul_of_nonneg_left
      (class_cost144 he i) (by norm_num)))
  rw [mul_sum]
  refine (sum_le_sum (s:=univ) fun i _ => hi i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

theorem charge144 {B : ℝ} (hn : 0 < Fintype.card V) (hd : 0 < d)
    (hg : estimates142 d G) (hq : Q d q) (hb : 0 ≤ B) (hc : cover144 G d q B) :
    total143 G q ≤ (Fintype.card V:ℝ) + q*B + 2*10^10*(d:ℝ)^2 :=
  (total144 (hg.1 q hq).1 hb hc).trans (add_le_add le_rfl (summed144 hn hd hg hq))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.summed144
#print axioms PaperB.Overlap107.charge144
