module
public import Ledger57

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Next57
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

open Local56 Rows55 Independent44 Lift52 Rates49
variable {C : Type*} [Fintype C] {G : Network V} {L₀ : V → Finset C}
variable (f : LState G L₀ → ℝ) (u b : ℝ)
variable (i : C) (t : LState G L₀)

/-- Only the graph geometry, spectral weights and variance charges remain here. -/
def LocalData (w : V → V → ℝ) (a k g R : ℝ) :=
  ∃ (N : Network V) (L z : ℝ)
      (p r : Space i t → V → ℝ) (d : Space i t → ℝ),
    let m := data (value f u b i t) b
    let μ := mass b i t
    let l := act b t
    L ≤ 1/4 ∧ 0 < z ∧ z ≤ 1 ∧ L ≤ z^2 ∧
    regular G N ∧ weightOK G w ∧ (∀ v, l v ≤ L) ∧
    (∀ j x, p j x * r j x = l x * m.b j x) ∧
    (∀ j, 0 ≤ d j) ∧
    (∀ j f, -(d j) * (∑ x, f x ^ 2) ≤ Star53.Q (adj N (p j)) f) ∧
    Nonempty (Ledger V μ d r L z (mean μ (m.E l))
      (mean μ (Diff f u b i t w)) (mean μ (Diff f u b i t (Flat V)))
      (mean μ (m.J l N) - mean μ (m.J l G)) (mean μ (I m l N)) a k g R)

theorem per {w : V → V → ℝ} {a k g : ℝ} {R : C → LState G L₀ → ℝ} (hb : 0 < b)
    (h : ∀ i t, LocalData f u b i t w a k g (R i t)) :
    Per f u b a k g w R := by
  intro i t
  obtain ⟨N,L,z,p,r,d,hL,hz,hz',hl,hN,hw,hv,hw',hd,hp,⟨q⟩⟩ := h i t
  let m := data (value f u b i t) b
  have c := matched f u i t hb hN.1 hv hL
  have s : m.Spatial (act b t) N L p r d :=
    ⟨hw',fun j x => bounded hb (hv x) (mem_insert_self _ _) j,hd,hp⟩
  have e := signed m (act b t) c (actual f u b i t) (projection N hb _) hL hz hz' hl s
  have inc := residual f u i t hN hb hw (fun x => (hv x).trans (by linarith))
  have hcost := pay c.background hL hz inc q
  have hJ : av b i t (J f u i) = mean (mass b i t) (m.J (act b t) G) := by
    rw [field_J f u b i t hb]
    rfl
  have hE : av b i t (E f u b i) = mean (mass b i t) (m.E (act b t)) := by
    rw [field_E f u b i t hb]
    rfl
  rw [hJ,hE,field_H f u b i t hb,field_H f u b i t hb]
  linarith! only [e,hcost]
#print axioms per
end Next57

