module
public import Block53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {L z : ℝ}

lemma exchange (μ : Ω → ℝ) (G : Network V) (f : Ω → V → V → ℝ) :
    mean μ (fun i => edges G (f i)) = edges G (fun x y => mean μ (fun i => f i x y)) := by
  unfold mean edges
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

structure Fields (Ω V : Type*) where
  A : Ω → V → Prop
  F : Ω → V → ℝ
  e : Ω → V → V → ℝ
  b : Ω → V → ℝ
  p : Ω → V → ℝ
  Q : Ω → V → V → ℝ
  r : Ω → V → V → ℝ

namespace Fields
variable (m : Fields Ω V) (a : V → ℝ)

def left (i : Ω) (x y : V) := m.F i x - m.e i x y
def star (i : Ω) (x y : V) :=
  a x*a y * kernel (m.b i x) (m.b i y) (m.p i x) (m.p i y)
def owed (L : ℝ) (i : Ω) (x y : V) :=
  a x*a y * bill L (m.Q i x y) (m.b i x) (m.r i x y)

def Consistent (G : Network V) (μ : Ω → ℝ) (L : ℝ) :=
  ∀ x y, y ∈ G.nb x → Split μ L (fun i => m.left i x y * m.left i y x)
    (fun i => m.b i x) (fun i => m.b i y)
    (fun i => m.p i x) (fun i => m.p i y)
    (fun i => m.Q i x y) (fun i => m.Q i y x)
    (fun i => m.r i x y) (fun i => m.r i y x)

theorem assemble (hμ : ∀ i, 0 ≤ μ i) (ha : ∀ x, 0 < a x) (hL : L ≤ 1/4)
    (c : m.Consistent G μ L) :
    mean μ (fun i => edges G (m.star a i)) ≤
      mean μ (fun i => edges G (prod a (m.left i))) +
      2 * mean μ (fun i => edges G (m.owed a L i)) := by
  rw [exchange,exchange,exchange]
  let f := fun x y => mean μ (fun i => prod a (m.left i) x y)
  let g := fun x y => mean μ (fun i => m.owed a L i x y)
  have e : edges G f + 2 * edges G g = edges G (fun x y => f x y + 1*(g x y + g y x)) := by
    rw [both,mul_one]
  rw [e]
  refine cmp fun x y hy => ?_
  have h := cond_bound hμ (c x y hy) hL
  unfold f g star prod owed
  rw [one_mul,scalar,scalar,scalar,scalar,mul_comm (a y) (a x),← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg (ha _).le (ha _).le)

def rem (G : Network V) (i : Ω) :=
  edges G (fun x y => a x * m.r i x y ^ 2)
def info (G : Network V) (i : Ω) :=
  ∑ x, a x * (m.b i x)^2 * ∑ y ∈ G.nb x, m.Q i x y

omit [Fintype Ω] in
theorem loss (ha : ∀ x, 0 < a x) (hu : ∀ x, a x ≤ L)
    (hQ : ∀ i x y, 0 ≤ m.Q i x y) (G : Network V) (i : Ω) :
    edges G (m.owed a L i) ≤
      76*L * m.rem a G i + 1152*L^2 * m.info a G i := by
  unfold edges rem info
  simp only [edges,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hx := ha x
  have h₀ := hx.trans_le (hu x)
  have eq := hQ i x y
  have eh : 0 ≤ a x * bill L (m.Q i x y) (m.b i x) (m.r i x y) := by
    unfold bill
    positivity
  have d := mul_le_mul_of_nonneg_left (hu y) eh
  unfold owed bill at *
  linarith only [d]

end Fields
#print axioms Fields.assemble
end Star53
