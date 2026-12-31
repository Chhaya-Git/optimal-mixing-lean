module
public import Account55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

open Independent44 Lift52 Rates49
variable {C : Type*} [Fintype C] {G : Network V} {L₀ : V → Finset C}
variable (f : LState G L₀ → ℝ) (u b : ℝ) (i : C) (t : LState G L₀)

/-- Fixed background assumptions with explicit disintegrations over branch exteriors. -/
def LocalData (w : V → V → ℝ) (a k g R : ℝ) :=
  ∃ (N : Network V) (m : Fields (Space i t) V) (L z : ℝ)
      (p r : Space i t → V → ℝ) (d : Space i t → ℝ),
    let μ := mass b i t
    let l := act b t
    L ≤ 1/4 ∧ 0 < z ∧ z ≤ 1 ∧ L ≤ z^2 ∧
    m.F = value f u b i t ∧
    m.Match l N μ L ∧ m.Spatial l N L p r d ∧
    Nonempty (Account V μ d r L z (mean μ (m.E l))
      (mean μ (Diff f u b i t w)) (mean μ (Diff f u b i t (Flat V)))
      (mean μ (m.J l N) - mean μ (m.J l G)) (mean μ (m.I l N)) a k g R)

theorem supply {w : V → V → ℝ} {a k g R : ℝ}
    (h : LocalData f u b i t w a k g R) : Star53.Star f u b i t w a k g R := by
  obtain ⟨N,m,L,z,p,r,d,hL,hz,hz',hl,he,c,s,⟨q⟩⟩ := h
  exact ⟨N,m,L,z,p,r,d,hL,hz,hz',hl,he,c,s,pay c.background hL hz q⟩

#print axioms Rows55.supply
end Rows55
