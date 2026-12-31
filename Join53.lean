module
public import Spatial53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {L z : ℝ}
namespace Fields
variable (m : Fields Ω V) (a : V → ℝ)
structure Spatial (G : Network V) (L : ℝ) (w t : Ω → V → ℝ) (d : Ω → ℝ) : Prop where
  product : ∀ i x, w i x * t i x = a x * m.b i x
  prob : ∀ i x, 0 ≤ m.p i x ∧ m.p i x ≤ L
  pos : ∀ i, 0 ≤ d i
  adj_bound : ∀ i f, -(d i) * (∑ x, f x ^ 2) ≤ Star53.Q (adj G (w i)) f

def penalty (L : ℝ) (d : Ω → ℝ) (t : Ω → V → ℝ) (i : Ω) :=
  d i / (1-2*L) * ∑ x, t i x ^ 2

theorem signed (c : m.Match a G μ L) (hL : L ≤ 1/4)
    (hz : 0 < z) (hz' : z ≤ 1) (hl : L ≤ z^2)
    {w t : Ω → V → ℝ} {d : Ω → ℝ} (s : m.Spatial a G L w t d) :
    0 ≤ mean μ (m.J a G) + (z+2304*L^2)*mean μ (m.E a) +
          (z+152*L)*mean μ (m.I a G) + mean μ (penalty L d t) := by
  have h := m.aggregate a c hL hz hz' hl
  have b : mean μ (fun i => -1*penalty L d t i) ≤ mean μ (fun i => edges G (m.star a i)) := by
    refine mono c.background fun i => ?_
    rw [neg_one_mul,penalty,← neg_mul]
    exact atSample m a (w i) (t i) i (s.product i) (s.prob i) (by linarith) (s.pos i)
      (s.adj_bound i)
  rw [scalar] at b
  linarith only [b,h]
end Fields
#print axioms Fields.signed
end Star53
