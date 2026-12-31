module
public import Tight57

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Next57
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

variable (m : Fields Ω V) (a : V → ℝ)
def I (G : Network V) (j : Ω) := loss G a (m.A j) (m.e j)
open Fields
theorem aggregate (c : m.Match a G μ L)
    (f0 : ∀ j x, ¬m.A j x → m.F j x = 0)
    (pr : mean μ (m.rem a G) ≤ mean μ (I m a G)) (hL : L ≤ 1/4)
    (hz : 0 < z) (hz' : z ≤ 1) (hl : L ≤ z^2) :
    mean μ (fun i => edges G (m.star a i)) ≤
      mean μ (m.J a G) + (z + 2304*L^2)*mean μ (m.E a) +
          (z + 152*L)*mean μ (I m a G) := by
  have h₁ := m.assemble a c.background c.pos hL c.pair
  have h₂ := mono c.background fun i => tighter G c.pos
      (fun x => (c.act x).trans hl) hz hz' (m.A i) (m.F i) (m.e i) (c.off i) (f0 i)
  change mean μ (fun i => edges G (prod a (m.left i))) ≤
    mean μ (fun i => m.J a G i + z*(I m a G i + m.E a i)) at h₂
  rw [add,scalar,add] at h₂
  have h₃ := mono c.background (m.loss a c.pos c.act c.chances G)
  rw [add,scalar,scalar] at h₃
  by_cases hv : Nonempty V
  · have h₀ := (c.pos hv.some).le.trans (c.act hv.some)
    linarith only [h₁,h₂,h₃, mul_le_mul_of_nonneg_left pr h₀,
      mul_le_mul_of_nonneg_left c.rows (sq_nonneg L)]
  have : IsEmpty V := not_nonempty_iff.mp hv
  simp [edges,Fields.E,Fields.J,I,energy,Next57.loss,mean]
theorem signed (c : m.Match a G μ L)
    (f0 : ∀ j x, ¬m.A j x → m.F j x = 0)
    (pr : mean μ (m.rem a G) ≤ mean μ (I m a G)) (hL : L ≤ 1/4)
    (hz : 0 < z) (hz' : z ≤ 1) (hl : L ≤ z^2)
    {w t : Ω → V → ℝ} {d : Ω → ℝ} (s : m.Spatial a G L w t d) :
    0 ≤ mean μ (m.J a G) + (z+2304*L^2)*mean μ (m.E a) +
          (z+152*L)*mean μ (I m a G) + mean μ (penalty L d t) := by
  have h := aggregate m a c f0 pr hL hz hz' hl
  have b : mean μ (fun i => -1*penalty L d t i) ≤ mean μ (fun i => edges G (m.star a i)) := by
    refine mono c.background fun i => ?_
    rw [neg_one_mul,penalty,← neg_mul]
    exact atSample m a (w i) (t i) i (s.product i) (s.prob i) (by linarith) (s.pos i)
      (s.adj_bound i)
  rw [scalar] at b
  linarith only [b,h]

end Next57
