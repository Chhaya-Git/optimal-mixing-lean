module
public import Target50Replay

@[expose] public section

/-! A one-pair exponential bound for two bounded real label functions. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB
namespace TiltBO50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s : ℕ} {ℓ r x y u B z : ℝ}

open DrawO50

def pair (a b : I → ℝ) (i j : I) := a i*b j + a j*b i

def matrix (G : Network V) (r : ℝ) (x y : V) := (if y ∈ G.nb x then 1 else 0) - r

def form (G : Network V) (r : ℝ) (f g : V → ℝ) :=
  ∑ x, ∑ y, matrix G r x y * f x * g y

def mass (a : I → ℝ) := ∑ i, |a i|

def energy (b : I → ℝ) := ∑ i, b i^2

def E (p a : I → ℝ) := ∑ i, p i*a i

def mgf (p a b : I → ℝ) (z : ℝ) :=
  ∑ i : I × I, p i.1*p i.2*exp (z*pair a b i.1 i.2)

lemma exp_small (hu : u ≤ 1/2) : exp u ≤ 1+u+2*u^2 := by
  have he : exp u ≤ 1/(1-u) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-u)]
    refine (mul_le_mul_of_nonneg_left
      (show 1-u ≤ exp (-u) by linarith [add_one_le_exp (-u)]) (exp_pos u).le).trans_eq ?_
    rw [← exp_add,add_neg_cancel,exp_zero]
  refine he.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-u)]
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]

lemma scalar (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |u| ≤ B) (hv : |v| ≤ B)
    (hz : 0 ≤ z) (hb : z*B ≤ 1/4) :
    exp (z*(x*v+y*u)) ≤ 1 + z*(x*v+y*u) + 4*z^2*(|x| *v^2+|y| *u^2) := by
  have h (w t : ℝ) (hw : |w| ≤ 1) (ht : |t| ≤ B) : w*t ≤ B :=
    (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans ht)
  refine (exp_small (by linarith only [hb,mul_le_mul_of_nonneg_left (h _ _ hx hv) hz,
    mul_le_mul_of_nonneg_left (h _ _ hy hu) hz] : z*(x*v+y*u) ≤ 1/2)).trans ?_
  have hs (w : ℝ) (hw : |w| ≤ 1) : w^2 ≤ |w| := by
    rw [← sq_abs]
    exact pow_le_of_le_one (abs_nonneg _) hw (by decide)
  have he : (x*v+y*u)^2 ≤ 2*(|x| *v^2+|y| *u^2) := by
    linarith only [sq_nonneg (x*v-y*u),mul_le_mul_of_nonneg_right (hs _ hx) (sq_nonneg v),
      mul_le_mul_of_nonneg_right (hs _ hy) (sq_nonneg u)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg z)]

lemma nonnegative (h : Law p) (a b : I → ℝ) (z : ℝ) : 0 ≤ mgf p a b z :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (h.nonneg _) (h.nonneg _)) (exp_pos _).le

lemma tensor (p f g : I → ℝ) :
    (∑ i, ∑ j, p i*p j*(f i*g j)) = E p f * E p g := by
  rw [E,E,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma transpose (p f g : I → ℝ) :
    (∑ i, ∑ j, p i*p j*(f j*g i)) = E p f * E p g := by
  rw [sum_comm,← tensor]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem exponential (h : Law p) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ B)
    (hz : 0 ≤ z) (hu : z*B ≤ 1/4) :
    mgf p a b z ≤ exp (2*z*E p a*E p b + 8*z^2*E p (fun i => |a i|)*E p (fun i => b i^2)) := by
  rw [mgf,Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (scalar (ha i) (ha j) (hb i) (hb j) hz hu) (mul_nonneg (h.nonneg i) (h.nonneg j))).trans ?_
  refine le_trans ?_ (add_one_le_exp _)
  simp only [mul_add,mul_one,mul_left_comm (p _ * p _) z,
    mul_left_comm (p _ * p _) (4*z^2),sum_add_distrib,← mul_sum]
  rw [tensor p a b,transpose p a b,tensor p (fun i => |a i|) (fun i => b i^2),
    transpose p (fun i => |a i|) (fun i => b i^2)]
  simp only [h.total,mul_one]
  exact le_of_eq (by ring)

end TiltBO50
#print axioms TiltBO50.exponential
