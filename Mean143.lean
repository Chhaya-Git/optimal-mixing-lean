module
public import Main143

@[expose] public section

/-! Only a bound on the average total list size is needed to lower bound the tensorisation constant. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant
variable {V : Type} [Fintype V] {G : Network V} {q : ℕ} {K : ℝ}

def total143 (G : Network V) (q : ℕ) :=
  ∑ v, ∑ s : G.State (Fin q), G.uniform s * ((G.legal v s).card:ℝ)

theorem mean143 {B : ℝ} (hn : 0 < Fintype.card V) (he : Nonempty (G.State (Fin q)))
    (hk : 0 ≤ K) (h : tensor143 G q K) (hb : 0 < B)
    (ht : total143 G q ≤ Fintype.card V * B) : log (q:ℝ) ≤ K*log B := by
  let a (v : V) (s : G.State (Fin q)) := ((G.legal v s).card:ℝ)
  have aux (v : V) (s : G.State (Fin q)) :
      log (a v s) ≤ a v s / B - 1 + log B := by
    have ha : 0 < a v s := G.size_pos v s
    have hx := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at hx
    exact sub_le_iff_le_add.mp hx
  have h1 (v : V) : log (q:ℝ) ≤ K * ((∑ s, G.uniform s * a v s) / B - 1 + log B) := by
    refine (et_lower143 he v h).trans (mul_le_mul_of_nonneg_left ?_ hk)
    refine (sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (aux v s)
      (G.uniform_pos _).le).trans_eq ?_
    simp only [mul_add,mul_sub,mul_one,←mul_div_assoc,sum_add_distrib,sum_sub_distrib,
      ←sum_div,←sum_mul,G.uniform_sum,one_mul]
  have hu := sum_le_sum (s:=univ) (fun v _ => h1 v)
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_add_distrib,sum_sub_distrib,←sum_div,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one] at hu
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (Fintype.card V:ℝ))
  rw [mul_left_comm (Fintype.card V:ℝ)]
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hk)
  exact add_le_of_nonpos_left (sub_nonpos.mpr ((div_le_iff₀ hb).mpr ht))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mean143
