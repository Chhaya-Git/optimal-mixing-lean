module
public import Levels50Replay

@[expose] public section

/-! A quadratic exponential moment for vectors with bounded entries. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 SlotsBF50 EnsembleY50 RangeF50
namespace PairBS50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

open DrawO50

lemma sharp (hx : |x| ≤ 1/100) : exp x ≤ 1 + x + (51/100)*x^2 := by
  have h := (le_abs_self _).trans (Real.exp_bound (hx.trans (by norm_num : (1:ℝ)/100 ≤ 1))
    (by decide : 0 < 3))
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h,sq_nonneg x,show |x|^3 ≤ 1/100*x^2 by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)]

lemma scalar (hx : |x| ≤ B) (hy : |w| ≤ B) (hs : |σ| = 1)
    (hz : 0 ≤ z) (hb : 2*z*B^2 ≤ 1/100) :
    exp (z*(x*(σ*w)+w*(σ*x))) ≤ 1 + 2*z*σ*(x*w) + 204/100*z^2*(x^2*w^2) := by
  have he : |z*(x*(σ*w)+w*(σ*x))| ≤ 1/100 := by
    rw [show z*(x*(σ*w)+w*(σ*x))=2*z*σ*(x*w) by ring,abs_mul,abs_mul,hs,mul_one,
      abs_of_nonneg (by positivity : 0 ≤ 2*z),abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))
      (by positivity : 0 ≤ 2*z)).trans (by rwa [← sq])
  have hσ : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  refine (sharp he).trans_eq ?_
  rw [show z*(x*(σ*w)+w*(σ*x))=2*z*σ*(x*w) by ring,mul_pow,mul_pow,hσ]
  ring

lemma exponential {p a : I → ℝ} (h : Law p) (ha : ∀ i, |a i| ≤ B) (hs : |σ|=1)
    (hz : 0 ≤ z) (hu : 2*z*B^2 ≤ 1/100) :
    mgf p a (fun i => σ*a i) z ≤
      exp (2*z*σ*(E p a)^2 + 204/100*z^2*(E p (fun i => a i^2))^2) := by
  rw [mgf,Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (scalar (ha i) (ha j) hs hz hu) (mul_nonneg (h.nonneg i) (h.nonneg j))).trans ?_
  refine le_trans ?_ (add_one_le_exp _)
  simp only [mul_add,mul_one,mul_left_comm (p _ * p _) (2*z*σ),
    mul_left_comm (p _ * p _) (204/100*z^2),sum_add_distrib,← mul_sum]
  rw [tensor p a a,tensor p (fun i => a i^2) (fun i => a i^2)]
  simp only [h.total,mul_one]
  exact le_of_eq (by ring)

end PairBS50
#print axioms PairBS50.exponential
