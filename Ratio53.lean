module
public import Endpoint53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


/-! Reveal the other branch under the fixed exterior distribution.
No independence of the two revealed fields is needed. -/
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {L t u : ℝ}

structure Side (μ : Ω → ℝ) (L t u : ℝ) where
  a : ℝ
  Q : Ω → ℝ
  r : Ω → ℝ
  t0 : 0 ≤ t
  tL : t ≤ L
  u0 : 0 ≤ u
  uL : u ≤ L
  q0 : ∀ j, 0 ≤ Q j
  qL : ∀ j, Q j ≤ L
  qmean : mean μ Q = u
  rmean : mean μ r = 0
  pL : ∀ j, t * ((1-Q j)/(1-u)) ≤ L

namespace Side
variable (v : Side μ L t u)
def rho (j : Ω) := (1-v.Q j)/(1-u)
def dev (j : Ω) := v.rho j - 1
def b (j : Ω) := v.a*v.rho j + v.r j
def P (j : Ω) := t*v.rho j
def delta (j : Ω) := v.a*v.dev j + v.r j
def moment (μ g : Ω → ℝ) := mean μ (fun j => g j ^ 2)
lemma lower (hL : L ≤ 1/4) (j : Ω) : 1/2 ≤ v.rho j := by
  rw [rho,le_div_iff₀ (show 0 < 1-u by linarith [v.uL])]
  linarith [v.qL j,v.u0]
lemma devFormula (hL : L ≤ 1/4) (j : Ω) :
    v.dev j = (1/(1-u))*(u-v.Q j) := by
  have hu : 0 < 1-u := by linarith [v.uL]
  rw [dev,rho]
  field_simp
  ring
lemma devMean (hp : ∑ j, μ j = 1) (hL : L ≤ 1/4) : mean μ v.dev = 0 := by
  rw [funext (v.devFormula hL),scalar,sub,constant hp,v.qmean,sub_self,mul_zero]
lemma deltaMean (hp : ∑ j, μ j = 1) (hL : L ≤ 1/4) : mean μ v.delta = 0 := by
  unfold delta
  rw [add,scalar,v.devMean hp hL,v.rmean,mul_zero,add_zero]
lemma devMoment (hμ : ∀ j, 0 ≤ μ j) (hp : ∑ j, μ j = 1)
    (hL : L ≤ 1/4) : moment μ v.dev ≤ 4*L*u := by
  have h : 0 < 1-u := by linarith [v.uL]
  have hc : 1/(1-u) ≤ (2:ℝ) := by rw [div_le_iff₀ h]; linarith [v.uL]
  have ht : (1/(1-u))^2 ≤ 4 := by nlinarith [show 0 ≤ 1/(1-u) by positivity]
  have eq : moment μ v.dev ≤
      mean μ (fun j => 4*(L*v.Q j - (2*u)*v.Q j + u^2)) := by
    refine mono hμ ?_
    intro j
    rw [v.devFormula hL,mul_pow]
    have hz := mul_le_mul_of_nonneg_right (v.qL j) (v.q0 j)
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (u-v.Q j)),hz]
  rw [scalar,add,sub,scalar,scalar,v.qmean,constant hp] at eq
  nlinarith only [eq,sq_nonneg u]
lemma deltaMoment (hμ : ∀ j, 0 ≤ μ j) (hp : ∑ j, μ j = 1)
    (hL : L ≤ 1/4) : moment μ v.delta ≤ 2 * moment μ v.r + 8*L*v.a^2*u := by
  have z := mono hμ fun j => square_add (v.a*v.dev j) (v.r j)
  simp only [mul_pow,add,scalar] at z
  unfold moment delta
  have h := v.devMoment hμ hp hL
  unfold moment at h
  linarith only [z, mul_le_mul_of_nonneg_left h (sq_nonneg v.a)]
lemma mass (hμ : ∀ j, 0 ≤ μ j) (hL : L ≤ 1/4) :
    v.a^2*u ≤ 8 * mean μ (fun j => v.b j ^ 2 * v.Q j) + 8*L * moment μ v.r := by
  have z : mean μ (fun j => v.a^2*v.Q j) ≤
      mean μ (fun j => 8*(v.b j^2 * v.Q j) + 8*L*v.r j^2) := by
    refine mono hμ ?_
    intro j
    have e : v.a^2 ≤ 8*v.b j^2+8*v.r j^2 := by
      have hh : 1/4 ≤ v.rho j ^ 2 := by nlinarith [v.lower hL j]
      have hh' := square_add (v.b j) (-v.r j)
      rw [show v.b j + -v.r j = v.a*v.rho j by unfold b; ring,mul_pow,neg_sq] at hh'
      linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg v.a),hh']
    linarith only [mul_le_mul_of_nonneg_right e (v.q0 j),
      mul_le_mul_of_nonneg_right (v.qL j) (sq_nonneg (v.r j))]
  rw [scalar,v.qmean,add,scalar,scalar] at z
  exact z
end Side
end Star53
