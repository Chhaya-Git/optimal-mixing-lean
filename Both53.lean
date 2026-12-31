module
public import Ratio53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {L t u : ℝ}
namespace Side
variable (v : Side μ L t u) (w : Side μ L u t)
def displacement (j : Ω) := t*v.dev j + u*w.dev j
lemma dispMean (hp : ∑ j, μ j = 1) (hL : L ≤ 1/4) :
    mean μ (v.displacement w) = 0 := by
  unfold displacement
  rw [add,scalar,scalar,v.devMean hp hL,w.devMean hp hL,mul_zero,mul_zero,add_zero]

lemma dispMoment (hμ : ∀ j, 0 ≤ μ j) (hp : ∑ j, μ j = 1) (hL : L ≤ 1/4) :
    moment μ (v.displacement w) ≤ 16*L*u := by
  have z := mono hμ fun j => square_add (t*v.dev j) (u*w.dev j)
  simp only [mul_pow,add,scalar] at z
  have h₁ := v.devMoment hμ hp hL
  have h₂ := w.devMoment hμ hp hL
  have ha : 0 ≤ L := v.t0.trans v.tL
  have ht : t^2 ≤ 1 := by nlinarith [v.t0,v.tL]
  have hu : u^2*t ≤ u := by
    have ez : u*t ≤ 1 := by nlinarith [v.t0,v.u0,v.tL,v.uL]
    nlinarith only [mul_le_mul_of_nonneg_left ez v.u0]
  unfold moment at h₁ h₂ ⊢
  unfold displacement
  linarith only [z,mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg u),mul_le_mul_of_nonneg_left hu ha,
    mul_le_mul_of_nonneg_left ht (mul_nonneg ha v.u0)]

def cost := 4*moment μ v.r + 144*L*v.a^2*u

lemma remainder (hμ : ∀ j, 0 ≤ μ j) (hp : ∑ j, μ j = 1)
    (hL : L ≤ 1/4) {s : ℝ} (hs : 1/2 ≤ s) :
    mean μ (fun j => (v.delta j + v.a*v.displacement w j / s)^2) ≤ v.cost := by
  have z := mono hμ fun j => shift_square hs v.a (v.delta j) (v.displacement w j)
  rw [add,scalar,scalar] at z
  have h₁ := v.deltaMoment hμ hp hL
  have h₂ := v.dispMoment w hμ hp hL
  unfold cost
  unfold moment at h₁ h₂ ⊢
  linarith only [z,h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg v.a)]

theorem compare (hμ : ∀ j, 0 ≤ μ j) (hp : ∑ j, μ j = 1)
    (hL : L ≤ 1/4) :
    mean μ (fun j => v.b j*w.b j/(1-v.P j-w.P j)) ≤
      v.a*w.a/(1-t-u) + v.cost + w.cost := by
  have hs : 1/2 ≤ 1-t-u := by linarith [v.tL,v.uL]
  have hd (j) : 1-t-u-v.displacement w j = 1-v.P j-w.P j := by
    unfold displacement dev P
    ring
  have ht (j) : 1/2 ≤ 1-t-u-v.displacement w j := by
    rw [hd,P,P]
    unfold rho
    linarith [v.pL j,w.pL j]
  have e := averaged hμ hp v.a w.a (1-t-u) hs ht (v.deltaMean hp hL)
    (w.deltaMean hp hL) (v.dispMean w hp hL)
  have ev (j) : v.a+v.delta j = v.b j := by unfold delta dev b; ring
  have ew (j) : w.a+w.delta j = w.b j := by unfold delta dev b; ring
  have ec : w.displacement v = v.displacement w :=
    funext fun _ => add_comm _ _
  have h := w.remainder v hμ hp hL hs
  rw [ec] at h
  simp only [ev,ew,hd] at e
  exact e.trans (add_le_add (add_le_add le_rfl (v.remainder w hμ hp hL hs)) h)

lemma cost_le (hμ : ∀ j, 0 ≤ μ j) (hL : L ≤ 1/4) :
    v.cost ≤ 76 * moment μ v.r + 1152*L * mean μ (fun j => v.b j ^ 2 * v.Q j) := by
  have h₁ : 0 ≤ L := v.t0.trans v.tL
  have h₂ : 0 ≤ moment μ v.r :=
    sum_nonneg fun j _ => mul_nonneg (hμ j) (sq_nonneg _)
  unfold cost
  have h₃ : L^2 ≤ 1/16 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left (v.mass hμ hL) h₁,
    mul_le_mul_of_nonneg_right h₃ h₂]
end Side
#print axioms Side.compare
end Star53
