module
public import Fibres55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

/-! At a fixed exterior of a radius-two ball, the free branches
resample independently. Zero activities allow unused indices. -/

structure Exterior (Ω V : Type*) [Fintype Ω] [Fintype V] (L H : ℝ) where
  μ : Ω → ℝ
  F : Ω → ℝ
  B : Ω → ℝ
  a : V → ℝ
  c : V → Ω → ℝ
  r : V → ℝ
  A : ∀ v, Refresh μ (c v) B (r v)
  D : V → Fibres V
  w : ℝ
  mass : ∀ i, 0 ≤ μ i
  pos : ∀ v, 0 ≤ a v
  upper : ∀ v, a v ≤ L
  flag : ∀ i, B i = ∑ v, a v * c v i
  wt : 0 ≤ w
  small : w ≤ 1 + ∑ v, a v * r v
  cap : w ≤ H
  disintegrate : ∀ v, cost (A v) F = (D v).cost

namespace Exterior
variable (e : Exterior Ω V L H)

def mass2 := mean e.μ (fun i => e.F i ^ 2)
def raised := mean e.μ (fun i =>
    (1+(∑ v, e.a v * e.r v)*e.w*damp (e.B i))*e.F i^2)
def form := ∑ v, (e.D v).birth

lemma posForm : 0 ≤ e.form := sum_nonneg fun _ _ => Fibres.nn _

lemma compare (hl : 0 ≤ L) :
    e.raised ≤ 1025*e.mass2 + 8*L*H * e.form := by
  have hb : ∀ i, 0 ≤ e.B i := by
    intro i
    rw [e.flag]
    exact sum_nonneg fun v _ => mul_nonneg (e.pos _) ((e.A v).range i).1
  have hv : fee e.r e.c e.B e.F e.A ≤ 2*e.form := by
    rw [fee,form,mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [e.disintegrate]
    exact Fibres.copies _
  refine (change e.a e.r e.c e.B e.F e.mass hb e.A e.pos e.upper rfl e.flag e.wt e.small).trans
    (add_le_add le_rfl ?_)
  have u := mul_le_mul_of_nonneg_left hv (by have := e.wt; positivity : 0 ≤ 4*L*e.w)
  linarith only [u,mul_le_mul_of_nonneg_right e.cap (mul_nonneg hl e.posForm)]

end Exterior
#print axioms Exterior.compare
end Rows55
