module
public import Fields53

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
def J (G : Network V) (i : Ω) := edges G (prod a (fun x _ => m.F i x))
def E (i : Ω) := energy a (m.F i)
def I (G : Network V) (i : Ω) := incident G a (m.A i) (m.e i)

structure Match (G : Network V) (μ : Ω → ℝ) (L : ℝ) : Prop where
  background : ∀ i, 0 ≤ μ i
  pos : ∀ x, 0 < a x
  act : ∀ x, a x ≤ L
  chances : ∀ i x y, 0 ≤ m.Q i x y
  off : ∀ i x y, y ∈ G.nb x → ¬m.A i x → m.e i x y = 0
  pair : m.Consistent G μ L
  projection : mean μ (m.rem a G) ≤ mean μ (m.I a G)
  rows : mean μ (m.info a G) ≤ mean μ (m.E a)

/-- A uniform comparison, for unnormalised weights, between the signed
edge statistic and the single-star statistic. -/
theorem aggregate (c : m.Match a G μ L) (hL : L ≤ 1/4)
    (hz : 0 < z) (hz' : z ≤ 1) (hl : L ≤ z^2) :
    mean μ (fun i => edges G (m.star a i)) ≤
      mean μ (m.J a G) + (z + 2304*L^2)*mean μ (m.E a) +
          (z + 152*L)*mean μ (m.I a G) := by
  have h₁ := m.assemble a c.background c.pos hL c.pair
  have h₂ := mono c.background fun i => cross G c.pos
      (fun x => (c.act x).trans hl) hz hz' (m.A i) (m.F i) (m.e i) (c.off i)
  change mean μ (fun i => edges G (prod a (m.left i))) ≤
    mean μ (fun i => m.J a G i + z*(m.I a G i + m.E a i)) at h₂
  rw [add,scalar,add] at h₂
  have h₃ := mono c.background (m.loss a c.pos c.act c.chances G)
  rw [add,scalar,scalar] at h₃
  by_cases hv : Nonempty V
  · have h₀ := (c.pos hv.some).le.trans (c.act hv.some)
    linarith only [h₁,h₂,h₃, mul_le_mul_of_nonneg_left c.projection h₀,
      mul_le_mul_of_nonneg_left c.rows (sq_nonneg L)]
  have : IsEmpty V := not_nonempty_iff.mp hv
  simp [edges,E,J,I,energy,incident,mean]
end Fields
#print axioms Fields.aggregate
end Star53
