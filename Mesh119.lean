module
public import Samples119
public import Chord119

@[expose] public section

/-! A product Gaussian controls each peak and its translates on the Fourier grid. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {B : Type} [Fintype B] {m n K : ℕ} {c r b : ℝ}

def mesh119 (n : ℕ) (b : ℝ) (a : B → Fin m) :=
  ∏ i, exp (-b*n*(arc119 (a i))^2)

theorem mesh_pos119 (n : ℕ) (b : ℝ) (a : B → Fin m) :
    0 < mesh119 n b a := prod_pos fun _ _ => exp_pos _

theorem mesh_sum119 (B : Type) [Fintype B] [DecidableEq B] (hK : 0 < K) (hn : 0 < n)
    (hm : m = K*n) (hb : 0 < b) (σ : Equiv.Perm (Fin m)) :
    (∑ a : B → Fin m, mesh119 n b (σ ∘ a)) ≤ (peakCost119 K b * √n) ^ Fintype.card B := by
  unfold mesh119
  simp only [Function.comp_apply]
  rw [←Fintype.prod_sum (fun _ : B => fun j : Fin m => exp (-b*n*(arc119 (σ j))^2)),
    prod_const,card_univ,Equiv.sum_comp σ (fun j => exp (-b*n*(arc119 j)^2))]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le)
    (sample_sum119 hK hn hm hb) _

theorem mesh_bound119 (hc : 0 < c) (a : B → Fin m) (n : ℕ) :
    exp (-c*‖fun i => arc119 (a i)‖^2)^n ≤
      mesh119 n (c/((Fintype.card B:ℝ)+1)) a := by
  let u := fun i => arc119 (a i)
  have hu (i : B) (_ : i ∈ univ) : (arc119 (a i))^2 ≤ ‖u‖^2 := by
    rw [←sq_abs,←Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
  have ht := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,card_univ] at ht
  rw [mesh119,←exp_sum,←exp_nat_mul,←mul_sum,exp_le_exp]
  change (n:ℝ)*(-c*‖u‖^2) ≤ _
  have hv : (∑ i, (arc119 (a i))^2) ≤ ((Fintype.card B:ℝ)+1)*‖u‖^2 :=
    ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonpos_left hv (by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)))
  apply le_of_eq
  field_simp

theorem arc_close119 (a : B → Fin m) (hr : 0 < r)
    (ha : ‖(fun i => root119 m (a i)) - (1 : B → ℂ)‖ ≤ r/2) :
    ‖fun i => arc119 (a i)‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
  have hi := chord119 (arc_le119 (a i))
  rw [arc_root119] at hi
  have hh : ‖root119 m (a i) - 1‖ ≤ r/2 :=
    (norm_le_pi_norm ((fun j => root119 m (a j)) - (1 : B → ℂ)) i).trans ha
  rw [Real.norm_eq_abs]
  linarith only [hh,hi]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mesh_pos119
#print axioms PaperB.Overlap107.mesh_sum119
#print axioms PaperB.Overlap107.mesh_bound119
#print axioms PaperB.Overlap107.arc_close119
