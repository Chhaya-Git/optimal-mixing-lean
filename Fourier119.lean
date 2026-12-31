module
public import Detect119

@[expose] public section

/-! Discrete Fourier inversion for an arbitrary complex weight per decoration, including the tilted laws. The grid is exact for every sample size. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V : Type} [Fintype C] [Fintype V] {d m : ℕ} {N : C → Finset C}
  {μ : marked118 C d → ℝ}

def polynomial119 (N : C → Finset C) (g : marked118 C d → ℂ) (t : reps118 N → ℂ) :=
  ∑ p, g p * ∏ b, t b ^ increment118 N p b

theorem polynomial_pow119 (V : Type) [Fintype V] (N : C → Finset C)
    (g : marked118 C d → ℂ) (t : reps118 N → ℂ) (ht : ∀ b, ‖t b‖ = 1) :
    polynomial119 N g t ^ Fintype.card V =
    ∑ f : V → marked118 C d, (∏ v, g (f v)) *
      ∏ b, t b ^ (∑ v, increment118 N (f v) b) := by
  rw [←card_univ,←prod_const,polynomial119,
    Fintype.prod_sum (fun _ : V => fun p => g p * ∏ b, t b ^ increment118 N p b)]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib,prod_comm (f:=fun v b => t b ^ increment118 N (f v) b)]
  refine congrArg (_ * ·) (prod_congr rfl fun b _ => ?_)
  exact (power_sum118 univ (norm_ne_zero_iff.mp ((ht b).trans_ne one_ne_zero)) _).symm

theorem fourier119 (hm : Fintype.card V*d < m) (N : C → Finset C)
    (g : marked118 C d → ℂ) :
    (∑ f : V → marked118 C d, if returns118 N f then ∏ v, g (f v) else 0) =
      (∑ a : reps118 N → Fin m,
        polynomial119 N g (fun b => root119 m (a b)) ^ Fintype.card V) /
        (m:ℂ) ^ Fintype.card (reps118 N) := by
  have hp : 0 < m := by omega
  apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast hp.ne' : (m:ℂ) ≠ 0))).mpr
  have h (a : reps118 N → Fin m) :=
    polynomial_pow119 V N g (fun b => root119 m (a b)) (fun _ => root_norm119 _)
  simp_rw [h]
  rw [sum_mul,sum_comm]
  refine sum_congr rfl fun f _ => ?_
  rw [←mul_sum]
  rw [orthogonal_vec119 hp (fun b => ∑ v, increment118 N (f v) b) (incr_bound119 hm N f)]
  unfold returns118
  split <;> simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.polynomial_pow119
#print axioms PaperB.Overlap107.fourier119
