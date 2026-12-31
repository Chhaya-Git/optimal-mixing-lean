module
public import Centred122

@[expose] public section

/-! The first variation of the imaginary part vanishes. All constants are uniform over directions. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

def taylor122 (N : C → Finset C) (μ : marked118 C d → ℝ) (A : ℝ) :=
  ∀ u : reps118 N → ℝ,
    let z := series118 N μ (fun e => Complex.exp (u e * Complex.I))
    1 - (A*‖u‖)^2 ≤ z.re ∧ |z.im| ≤ (A*‖u‖)^3

theorem angle_bound122 (N : C → Finset C) (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (u : reps118 N → ℝ) (p : marked118 C d),
      |angle119 u p| ≤ A*‖u‖ := by
  let g (p : marked118 C d) := ∑ b, |(increment118 N p b:ℝ)|
  have hg (p) (_ : p ∈ univ) : 0 ≤ g p := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ p, g p)+1,add_pos_of_nonneg_of_pos (sum_nonneg hg) one_pos,?_⟩
  intro u p
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : g p ≤ (∑ p, g p)+1 :=
    (single_le_sum hg (mem_univ p)).trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  unfold g
  rw [sum_mul]
  refine sum_le_sum fun b _ => ?_
  rw [abs_mul,mul_comm,←Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u b) (abs_nonneg _)

theorem Model120.taylor (H : Model120 N F D M μ) :
    ∃ A : ℝ, 0 < A ∧ taylor122 N μ A := by
  obtain ⟨A,hA,ha⟩ := angle_bound122 N d
  refine ⟨A,hA,?_⟩
  intro u
  dsimp only
  rw [angle_eq119]
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hc (x : ℝ) : (∑ p, μ p*x) = x := by rw [←sum_mul,H.law.total,one_mul]
  constructor
  · refine (hc (1-(A*‖u‖)^2)).symm.trans_le (sum_le_sum fun p _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (H.law.nn p)
    refine le_trans (sub_le_sub_left ?_ 1) (cos_bound121 _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha u p) 2
  conv_lhs =>
    arg 1
    rw [←sub_zero (∑ p, μ p * Real.sin (angle119 u p)),←H.angle u,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq (hc _))
  intro p _
  rw [←mul_sub,abs_mul,abs_of_nonneg (H.law.nn p)]
  exact mul_le_mul_of_nonneg_left ((sin_bound121 _).trans
    (pow_le_pow_left₀ (abs_nonneg _) (ha u p) 3)) (H.law.nn p)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.angle_bound122
#print axioms PaperB.Overlap107.Model120.taylor
