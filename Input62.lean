module
public import Graph61

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Cut62
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61
variable {a w u r ℓ m C₀ P : ℝ}

/-- Lower half of the centred weighted adjacency estimate, JS (62).
The vector y is the weight and v is an arbitrary real test. -/
def JS (G : Network V) (ℓ C₀ r : ℝ) :=
  ∀ y : V → ℝ, (∀ x, 0 ≤ y x) → (∀ x, y x ≤ 1) →
    ∀ D : ℝ, ℓ ≤ D → (∀ x, 0 < y x → ∑ z ∈ G.nb x, y z ≤ D) →
      ∀ v : V → ℝ,
        -C₀ * √(D*ℓ) * (∑ x, y x * v x ^2) ≤
          edges G (fun x z => y x * v x * (y z * v z)) - r * (∑ x, y x * v x)^2

def masses (p : V → ℝ) (a : ℝ) (x : V) := p x ^2 / a

def probe (p f : V → ℝ) (x : V) := f x / p x

omit [Fintype V] in
lemma identity (p f : V → ℝ) (x : V) :
    masses p a x * probe p f x = p x * f x / a := by
  unfold masses probe
  by_cases t : p x = 0
  · simp [t]
  by_cases h : a = 0
  · simp [h]
  field_simp

lemma cost (ha : 0 < a) (p f : V → ℝ) :
    (∑ x, masses p a x * probe p f x ^2) ≤ (∑ x, f x ^ 2) / a := by
  rw [sum_div]
  refine sum_le_sum fun x _ => ?_
  unfold masses probe
  by_cases t : p x = 0
  · simpa [t] using div_nonneg (sq_nonneg (f x)) ha.le
  exact le_of_eq (by field_simp)

lemma scale (p f : V → ℝ) (G : Network V) (a : ℝ) :
    edges G (fun x z => masses p a x * probe p f x * (masses p a z * probe p f z)) =
      Q (adj G p) f / a^2 := by
  rw [edge_form]
  simp only [edges,sum_div,identity,div_mul_div_comm,quadratic,sq]

end Cut62
