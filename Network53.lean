module
public import Corner53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


def edges (G : Network V) (f : V → V → ℝ) := ∑ x, ∑ y ∈ G.nb x, f x y

lemma rev (G : Network V) (f : V → V → ℝ) :
    edges G (fun x y => f y x) = edges G f := by
  have e (g : V → V → ℝ) : edges G g =
      ∑ x, ∑ y, if y ∈ G.nb x then g x y else 0 :=
    sum_congr rfl fun x _ => (Fintype.sum_ite_mem (G.nb x) (g x)).symm
  rw [e,e]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (G.sym y x) rfl rfl

lemma both (G : Network V) (f g : V → V → ℝ) (a : ℝ) :
    edges G (fun x y => f x y + a*(g x y + g y x)) =
    edges G f + (2*a)*edges G g := by
  have e := rev G g
  unfold edges at *
  simp only [sum_add_distrib,← mul_sum]
  rw [e]; ring

lemma cmp {f g : V → V → ℝ} (h : ∀ x y, y ∈ G.nb x → f x y ≤ g x y) :
    edges G f ≤ edges G g := sum_le_sum fun x _ => sum_le_sum fun y hy => h x y hy

def k (G : Network V) (a : V → ℝ) (A : V → Prop) (y : V) := load (G.nb y) a A

variable {a : V → ℝ} {A : V → Prop} {z : ℝ}
omit [Fintype V] in
lemma k_nn (G : Network V) (ha : ∀ x, 0 < a x) (A : V → Prop) (y : V) :
    0 ≤ k G a A y :=
  sum_nonneg fun x _ => ite_nonneg (ha x).le le_rfl

omit [Fintype V] in
lemma k_ge (ha : ∀ x, 0 < a x) {x y : V} (hy : y ∈ G.nb x) (h : A x) :
    a x ≤ k G a A y := by
  have e := single_le_sum (f:=fun w => if A w then a w else 0)
    (fun x _ => ite_nonneg (ha x).le le_rfl) ((G.sym x y).mp hy)
  rw [ite_eq_left h] at e
  exact e

def incident (G : Network V) (a : V → ℝ) (A : V → Prop) (e : V → V → ℝ) :=
  edges G (fun x y => a x * (1+k G a A y) * e x y ^ 2)

def energy (a f : V → ℝ) := ∑ x, a x * f x ^ 2
def prod (a : V → ℝ) (g : V → V → ℝ) :=
  fun x y => a x*a y*(g x y*g y x)

lemma fee_sum (G : Network V) (ha : ∀ x, 0 < a x) (A : V → Prop) (f : V → ℝ)
    (e : V → V → ℝ) :
    edges G (fun x y => fee (A x) (a x) (a y) (k G a A y) (e x y) (f y)) ≤
      incident G a A e + energy a f := by
  have h := rev G (fun y x => share (A x) (a x) (a y) (k G a A y) (f y))
  unfold edges at h
  unfold edges fee incident energy
  simp only [edges,sum_add_distrib]
  rw [h]
  exact add_le_add le_rfl (sum_le_sum fun y _ => share_sum (G.nb y) a A (ha y).le (f y))

theorem cross (G : Network V) (ha : ∀ x, 0 < a x) (haz : ∀ x, a x ≤ z^2)
    (hz : 0 < z) (hz' : z ≤ 1) (A : V → Prop) (f : V → ℝ)
    (e : V → V → ℝ) (he : ∀ x y, y ∈ G.nb x → ¬A x → e x y = 0) :
    edges G (prod a (fun x y => f x - e x y)) ≤
      edges G (prod a (fun x _ => f x)) + z*(incident G a A e + energy a f) := by
  let r := fun x y => fee (A x) (a x) (a y) (k G a A y) (e x y) (f y)
  have h : edges G (prod a (fun x y => f x - e x y)) ≤
      edges G (fun x y => prod a (fun x _ => f x) x y + z/2*(r x y + r y x)) := by
    exact cmp (fun x y hy => corner (ha x) (ha y) hz hz' (haz x) (haz y)
      (k_nn G ha A y) (k_nn G ha A x) (k_ge ha hy) (k_ge ha ((G.sym x y).mp hy))
      (he x y hy) (he y x ((G.sym x y).mp hy)) (f x) (f y))
  rw [both,show 2*(z/2) = z by ring] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (fee_sum G ha A f e) hz.le))
#print axioms cross
end Star53
