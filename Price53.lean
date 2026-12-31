module
public import Bridge53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


open Independent44 Lift52 Rates49
variable {C : Type*} [Fintype C] {L : V → Finset C}
variable (f : LState G L → ℝ) (u b : ℝ) (i : C) (t : LState G L)

/-! The subgraph N carries the tree-star edges. The difference of the
two J forms is the sparse-edge error. Only the three charges in
'allowance' need be controlled after the local identifications. -/
def Star (w : V → V → ℝ) (a k g R : ℝ) :=
  ∃ (N : Network V) (m : Fields (Space i t) V) (L z : ℝ)
      (p r : Space i t → V → ℝ) (d : Space i t → ℝ),
    let μ := mass b i t
    let l := act b t
    L ≤ 1/4 ∧ 0 < z ∧ z ≤ 1 ∧ L ≤ z^2 ∧
    m.F = value f u b i t ∧
    m.Match l N μ L ∧ m.Spatial l N L p r d ∧
    mean μ (m.J l N) - mean μ (m.J l G) +
      (z+152*L)*mean μ (m.I l N) + mean μ (Fields.penalty L d r)
        ≤ (a-(z+2304*L^2))*mean μ (m.E l) +
          k*mean μ (Diff f u b i t w) + g*mean μ (Diff f u b i t (Flat V)) + R

theorem per {w : V → V → ℝ} {a k g : ℝ} {R : C → LState G L → ℝ} (hb : 0 < b)
    (h : ∀ i t, Star f u b i t w a k g (R i t)) :
    Per f u b a k g w R := by
  intro i t
  obtain ⟨N,m,L,z,p,r,d,hL,hz,hz',hl,he,c,s,hcost⟩ := h i t
  have e := m.signed (act b t) c hL hz hz' hl s
  have hJ : av b i t (J f u i) = mean (mass b i t) (m.J (act b t) G) := by
    rw [field_J f u b i t hb]
    rw [← he]
    rfl
  have hE : av b i t (E f u b i) = mean (mass b i t) (m.E (act b t)) := by
    rw [field_E f u b i t hb]
    rw [← he]
    rfl
  rw [hJ,hE,field_H f u b i t hb,field_H f u b i t hb]
  linarith only [e,hcost]
#print axioms per
end Star53
