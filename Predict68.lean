module
public import Graph67

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Local56
variable {A : Type*} {D : Ω → A} {s : Ω} {f p φ : Ω → ℝ} {δ : ℝ}

def deviation (μ f : Ω → ℝ) (a : ℝ) := mean μ (fun j => (f j-a)^2)
def fluct (μ f : Ω → ℝ) := deviation μ f (mean μ f)
def test (φ f : Ω → ℝ) := fun j => φ j*f j

lemma expand (hs : ∑ j, μ j = 1) (f : Ω → ℝ) (a : ℝ) :
    deviation μ f a = mean μ (fun j => f j^2) - 2*a*mean μ f + a^2 := by
  unfold deviation
  have e (j : Ω) : (f j-a)^2 = f j^2-2*a*f j+a^2 := by ring
  simp_rw [e,Star53.add,Star53.sub,scalar,constant hs]

lemma predict (hs : ∑ j, μ j = 1) (f : Ω → ℝ) (a : ℝ) :
    fluct μ f ≤ deviation μ f a := by
  rw [fluct,expand hs,expand hs]
  nlinarith [sq_nonneg (a-mean μ f)]

lemma jensen (h : ∀ j, 0 ≤ μ j) (hs : ∑ j, μ j = 1) (f : Ω → ℝ) :
    mean μ f ^2 ≤ mean μ (fun j => f j^2) := by
  have e : 0 ≤ deviation μ f (mean μ f) :=
    sum_nonneg fun j _ => mul_nonneg (h j) (sq_nonneg _)
  rw [expand hs] at e
  linarith

lemma fraction {a b x y δ : ℝ} (hy : |y| ≤ 1) (hd : |x-y| ≤ δ) :
    (x*a-y*b)^2 ≤ 2*(a-b)^2+2*δ^2*a^2 := by
  have u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 2) (sq_nonneg a)
  have v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy 2) (sq_nonneg (a-b))
  rw [sq_abs] at u v
  linarith only [u,v,sq_nonneg (y*(a-b)-(x-y)*a)]

theorem smooth (h : ∀ j, 0 ≤ μ j) (hs : ∑ j, μ j = 1) (f : Ω → ℝ)
    (hφ : |φ s| ≤ 1) (ho : ∀ j, μ j ≠ 0 → |φ j-φ s| ≤ δ) :
    fluct μ (test φ f) ≤ 2*fluct μ f + 2*δ^2*mean μ (fun j => f j^2) := by
  refine (predict hs _ (φ s * mean μ f)).trans ?_
  unfold fluct deviation
  rw [← scalar μ 2,← scalar μ (2*δ^2),← Star53.add]
  refine sum_le_sum fun j _ => ?_
  by_cases hn : μ j = 0
  · simp [hn]
  exact mul_le_mul_of_nonneg_left (fraction hφ (ho j hn)) (h j)
#print axioms smooth

end Smooth68
