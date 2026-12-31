module
public import Common139

@[expose] public section

/-! A positive lower Rayleigh bound persists under powers of the
heat-bath operator. The argument uses only conditional projection and
positivity of the iterated operator on the residual. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Flags Flags.Secant
set_option maxHeartbeats 1500000
variable {V C : Type} [Fintype V] [Fintype C] {G : Network V}

theorem heat_symm142 (f g : G.State C → ℝ) :
    pair G.uniform (G.heat f) g = pair G.uniform f (G.heat g) := by
  simpa only [G.step_eq] using Walk.step_symmetric G.uniform (G.siteLaw C 0) f g

theorem heat_pos142 (f : G.State C → ℝ) :
    0 ≤ pair G.uniform (G.heat f) f := by
  let X := G.siteLaw C 0
  have h : pair G.uniform (G.heat f) f =
      (Fintype.card V : ℝ)⁻¹ * ∑ x, pair G.uniform ((X x).avg G.uniform f) f := by
    rw [← Chain.pair_sum_l]
    simp only [pair,Network.heat,Finset.sum_apply,mul_sum,div_eq_mul_inv,X,G.avg_draw]
    exact sum_congr rfl fun _ _ => by ring
  rw [h]
  refine mul_nonneg (by positivity) (sum_nonneg fun x _ => ?_)
  have he := (X x).centre G.uniform G.uniform_pos f ((X x).avg G.uniform f)
    (fun _ _ eq => (X x).same G.uniform eq f)
  simp only [mul_sub,sum_sub_distrib] at he
  rw [pair,sub_eq_zero.mp he]
  exact sum_nonneg fun s _ => mul_nonneg (G.uniform_pos s).le (mul_self_nonneg _)

theorem power_pos142 (k : ℕ) (f : G.State C → ℝ) :
    0 ≤ pair G.uniform (G.heat^[k] f) f := by
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    match k with
    | 0 =>
      rw [Function.iterate_zero_apply, pair_self]
      exact Chain.mass_nn _ G.uniform_pos f
    | 1 => exact heat_pos142 f
    | k+2 =>
      rw [Function.iterate_succ_apply',heat_symm142,Function.iterate_succ_apply]
      exact ih k (by omega) (G.heat f)

theorem heat_sub142 (k : ℕ) (f g : G.State C → ℝ) (ρ : ℝ) :
    G.heat^[k] (fun i => f i - ρ*g i) =
      fun i => G.heat^[k] f i - ρ*G.heat^[k] g i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    funext s
    simp only [Function.iterate_succ_apply',Network.heat,Network.draw,sum_sub_distrib,
      ←mul_sum,sub_div,mul_div_assoc]

theorem power_residual142 (k : ℕ) (f : G.State C → ℝ) (ρ : ℝ) :
    0 ≤ pair G.uniform (G.heat^[k+2] f) f -
      2*ρ*pair G.uniform (G.heat^[k+1] f) f + ρ^2*pair G.uniform (G.heat^[k] f) f := by
  have hh := power_pos142 k (fun i => G.heat f i - ρ*f i)
  rw [heat_sub142,←Function.iterate_succ_apply] at hh
  have hstep (n : ℕ) : pair G.uniform (G.heat^[n] f) (G.heat f) =
      pair G.uniform (G.heat^[n+1] f) f := by
    rw [Function.iterate_succ_apply',heat_symm142]
  have he : pair G.uniform (fun i => G.heat^[k+1] f i - ρ*G.heat^[k] f i)
        (fun i => G.heat f i - ρ*f i) =
      pair G.uniform (G.heat^[k+1] f) (G.heat f) -
      ρ * pair G.uniform (G.heat^[k] f) (G.heat f) -
      ρ * pair G.uniform (G.heat^[k+1] f) f + ρ^2 * pair G.uniform (G.heat^[k] f) f := by
    simp only [pair,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,hstep,hstep] at hh
  linarith only [hh]

theorem power142 {q : ℕ} (_hn : 0 < Fintype.card V) (f : G.State (Fin q) → ℝ)
    (_hp : 0 < mass G.uniform f) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ρ*mass G.uniform f ≤ pair G.uniform (G.heat f) f) (k : ℕ) :
    ρ^k*mass G.uniform f ≤ pair G.uniform (G.heat^[k] f) f := by
  have hstep (j : ℕ) : ρ * pair G.uniform (G.heat^[j] f) f ≤
      pair G.uniform (G.heat^[j+1] f) f := by
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply,pair_self]
      exact h
    | succ j ih =>
      linarith only [power_residual142 j f ρ,mul_le_mul_of_nonneg_left ih hρ.le]
  induction k with
  | zero => rw [Function.iterate_zero_apply,pair_self,pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hρ.le).trans (hstep k)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.heat_symm142
#print axioms PaperB.Overlap107.heat_pos142
#print axioms PaperB.Overlap107.power_pos142
#print axioms PaperB.Overlap107.heat_sub142
#print axioms PaperB.Overlap107.power_residual142
#print axioms PaperB.Overlap107.power142
