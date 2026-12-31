module
public import Denom53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


/-! Finite mean under a fixed double-star exterior. At both endpoints
the residual is centred and the linear terms disappear exactly. -/
variable {Ω : Type*} [Fintype Ω]
def mean (μ g : Ω → ℝ) := ∑ x, μ x * g x

lemma add (μ g h : Ω → ℝ) :
    mean μ (fun x => g x + h x) = mean μ g + mean μ h := by
  simp only [mean,mul_add,sum_add_distrib]

lemma sub (μ g h : Ω → ℝ) :
    mean μ (fun x => g x - h x) = mean μ g - mean μ h := by
  simp only [mean,mul_sub,sum_sub_distrib]

lemma scalar (μ : Ω → ℝ) (a : ℝ) (g : Ω → ℝ) :
    mean μ (fun x => a * g x) = a * mean μ g := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma mono {μ g h : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (e : ∀ x, g x ≤ h x) :
    mean μ g ≤ mean μ h :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (e x) (hμ x)

lemma constant {μ : Ω → ℝ} (hp : ∑ x, μ x = 1) (a : ℝ) :
    mean μ (fun _ => a) = a := by rw [mean,← sum_mul,hp,one_mul]

lemma perturb (a b x y s t : ℝ) (hs : 1/2 ≤ s) (ht : 1/2 ≤ s-t) :
    (a+x)*(b+y)/(s-t) ≤ a*b/s + b/s*x + a/s*y + (a*b/s^2)*t +
      (x+a*t/s)^2 + (y+b*t/s)^2 := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < s-t := by linarith
  have e : (a+x)*(b+y)/(s-t) = a*b/s + b/s*x + a/s*y + (a*b/s^2)*t +
      ((x+a*t/s)*(y+b*t/s))/(s-t) := by
    field_simp
    ring
  rw [e, add_assoc _ (_^2), add_le_add_iff_left, div_le_iff₀ ht']
  have h₁ := sq_nonneg ((x+a*t/s)-(y+b*t/s))
  have h₂ := mul_le_mul_of_nonneg_left ht
    (add_nonneg (sq_nonneg (x+a*t/s)) (sq_nonneg (y+b*t/s)))
  linarith only [h₁,h₂]

lemma averaged {μ X Y T : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hp : ∑ x, μ x = 1)
    (a b s : ℝ) (hs : 1/2 ≤ s) (ht : ∀ x, 1/2 ≤ s - T x)
    (hx : mean μ X = 0) (hy : mean μ Y = 0) (hz : mean μ T = 0) :
    mean μ (fun j => (a+X j)*(b+Y j)/(s-T j)) ≤ a*b/s +
      mean μ (fun j => (X j+a*T j/s)^2) + mean μ (fun j => (Y j+b*T j/s)^2) := by
  have t := mono hμ (fun j => perturb a b (X j) (Y j) s (T j) hs (ht j))
  simpa only [add,scalar,constant hp,hx,hy,hz,mul_zero,add_zero] using t

lemma square_add (a b : ℝ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]

lemma shift_square {s : ℝ} (hs : 1/2 ≤ s) (a b t : ℝ) :
    (b+a*t/s)^2 ≤ 2*b^2+8*a^2*t^2 := by
  refine (square_add _ _).trans ?_
  rw [div_pow,mul_pow]
  have h : 0 < s^2 := by nlinarith
  have he : a^2*t^2/s^2 ≤ 4*(a^2*t^2) := by
    rw [div_le_iff₀ h]
    nlinarith only [mul_le_mul_of_nonneg_left (by nlinarith only [hs] : 1 ≤ 4*s^2)
      (by positivity : 0 ≤ a^2*t^2)]
  linarith only [he]

end Star53
