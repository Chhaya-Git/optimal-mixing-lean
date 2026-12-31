module
public import Integral133
public import Connect133

@[expose] public section

/-! Continuous Fourier inversion imposes all return equations exactly.
It applies to arbitrary complex weights and in particular to symmetric
fluctuations on the same set of edges. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real MeasureTheory
set_option maxHeartbeats 1700000

def torus133 (B : Type) : Set (B → ℝ) :=
  Set.pi Set.univ (fun _ : B => Set.Ioc (-(Real.pi/2)) (3*Real.pi/2))

theorem integrable_torus133 {B : Type} [Fintype B] (a : ℂ) (k : B → ℤ) :
    IntegrableOn (fun u : B → ℝ => a * ∏ b, Complex.exp ((u b:ℂ)*Complex.I) ^ k b)
      (torus133 B) := by
  have hc : Continuous (fun u : B → ℝ => a * ∏ b, Complex.exp ((u b:ℂ)*Complex.I) ^ k b) := by
    refine continuous_const.mul (continuous_finsetProd _ fun b _ => ?_)
    simp_rw [←Complex.exp_int_mul]
    fun_prop
  let D := Set.pi Set.univ (fun _ : B => Set.Icc (-(Real.pi/2)) (3*Real.pi/2))
  have hd : IsCompact D := isCompact_univ_pi fun _ => isCompact_Icc
  exact (ContinuousOn.integrableOn_compact hd hc.continuousOn).mono_set
    (fun _ hu b hb => Set.Ioc_subset_Icc_self (hu b hb))

variable {C : Type} [Fintype C] {d : ℕ}

theorem fourier_torus133 (V : Type) [Fintype V] (N : C → Finset C)
    (g : marked118 C d → ℂ) :
    (∑ f : V → marked118 C d, if returns118 N f then ∏ v, g (f v) else 0) =
      (∫ u in torus133 (reps118 N),
        polynomial119 N g (fun b => Complex.exp ((u b:ℂ)*Complex.I)) ^ Fintype.card V) /
        (2*Real.pi:ℂ)^Fintype.card (reps118 N) := by
  have hp : (2*Real.pi:ℂ) ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  apply (eq_div_iff (pow_ne_zero _ hp)).mpr
  have h (u : reps118 N → ℝ) := polynomial_pow119 V N g
    (fun b => Complex.exp ((u b:ℂ)*Complex.I)) (fun b => Complex.norm_exp_ofReal_mul_I _)
  simp_rw [h]
  rw [sum_mul,integral_finsetSum]
  · refine sum_congr rfl fun f _ => ?_
    rw [integral_const_mul,torus133,
      integral133 (fun b => ∑ v, increment118 N (f v) b)]
    by_cases hf : returns118 N f
    · have hh : (fun b => ∑ v, increment118 N (f v) b) = 0 := funext hf
      rw [ite_eq_left hf,ite_eq_left hh]
    have hh : (fun b => ∑ v, increment118 N (f v) b) ≠ 0 := fun he => hf (congrFun he)
    rw [ite_eq_right hf,ite_eq_right hh,zero_mul,mul_zero]
  intro f _
  exact integrable_torus133 _ (fun b => ∑ v, increment118 N (f v) b)

theorem joint_torus133 (V : Type) [Fintype V] (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) (t : reps118 N → ℝ) :
    (∑ f : V → marked118 C d, if returns118 N f then
      (iid118 μ f:ℂ) * Complex.exp (Complex.I * ↑(∑ b, t b * sym133 N M f b)) else 0) =
    (∫ u in torus133 (reps118 N),
      polynomial119 N (fun p => (μ p:ℂ) * Complex.exp (Complex.I *
        ↑(wave133 N M p (fun b => t b / Real.sqrt (Fintype.card V)))))
        (fun b => Complex.exp ((u b:ℂ)*Complex.I)) ^ Fintype.card V) /
      (2*Real.pi:ℂ)^Fintype.card (reps118 N) := by
  rw [←fourier_torus133]
  refine sum_congr rfl fun f _ => ?_
  split
  · rw [sym_wave133,Complex.ofReal_sum,iid118,Complex.ofReal_prod,mul_sum,
        Complex.exp_sum,prod_mul_distrib]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.integrable_torus133
#print axioms PaperB.Overlap107.fourier_torus133
#print axioms PaperB.Overlap107.joint_torus133
