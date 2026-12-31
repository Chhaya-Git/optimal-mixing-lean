module
public import Match56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

open Rows55 Independent44 Lift52 Rates49
variable {C : Type*} [Fintype C] {G : Network V} {L₀ : V → Finset C}
variable (f : LState G L₀ → ℝ) (u b : ℝ) (i : C) (t : LState G L₀)

/-- Only the graph geometry, spectral weights and variance charges remain here. -/
def LocalData (w : V → V → ℝ) (a k g R : ℝ) :=
  ∃ (N : Network V) (L z : ℝ)
      (p r : Space i t → V → ℝ) (d : Space i t → ℝ),
    let m := data (value f u b i t) b
    let μ := mass b i t
    let l := act b t
    L ≤ 1/4 ∧ 0 < z ∧ z ≤ 1 ∧ L ≤ z^2 ∧
    Clean G N ∧ (∀ v, l v ≤ L) ∧
    (∀ j x, p j x * r j x = l x * m.b j x) ∧
    (∀ j, 0 ≤ d j) ∧
    (∀ j f, -(d j) * (∑ x, f x ^ 2) ≤ Star53.Q (adj N (p j)) f) ∧
    Nonempty (Account V μ d r L z (mean μ (m.E l))
      (mean μ (Diff f u b i t w)) (mean μ (Diff f u b i t (Flat V)))
      (mean μ (m.J l N) - mean μ (m.J l G)) (mean μ (m.I l N)) a k g R)

theorem supply (hb : 0 < b) {w : V → V → ℝ} {a k g R : ℝ}
    (h : LocalData f u b i t w a k g R) : Rows55.LocalData f u b i t w a k g R := by
  obtain ⟨N,L,z,p,r,d,hL,hz,hz',hl,hN,hv,he,hd,hp,q⟩ := h
  refine ⟨N,data (value f u b i t) b,L,z,p,r,d,hL,hz,hz',hl,rfl,
    matched f u i t hb hN hv hL,⟨he,?_,hd,hp⟩,q⟩
  exact fun j x => bounded hb (hv x) (mem_insert_self _ _) j

end Local56

