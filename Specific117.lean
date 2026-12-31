module
public import Witness117
public import TriangleScale116

@[expose] public section

/-! Quantitative quadratic witnesses at the one- and two-colouring
reference profiles. Only the mass and reversal constraints are used,
so the test also applies to perturbations that change colour proportions. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {d q : ℕ} {ℓ r : ℝ}

def pairJump117 (θ : ℝ) (b c : Cell q) :=
  jump116 θ b.1 c.1 * jump116 θ b.2 c.2

namespace Scale
variable (H : Scale d q ℓ r)
include H

theorem room117 : (d:ℝ) ≤ ((q:ℝ)-1)^2/10 := by
  have hl : ℓ ≤ ℓ^3 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) H.lp 2
    nlinarith only [mul_le_mul_of_nonneg_right hs (by linarith only [H.lp] : 0 ≤ ℓ)]
  have hr : 40*r ≤ q := by linarith only [H.high,hl,H.triangle_small116,H.lp]
  have h₁ : ((q:ℝ)/2)^2 ≤ ((q:ℝ)-1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [H.many]) 2
  rw [H.eqn]
  linarith only [h₁,mul_le_mul_of_nonneg_right hr H.qp.le]

theorem witness_one117 (x : Fin q → Fin q → ℝ) (hx : ∀ i j, x i j = x j i)
    (hz : (∑ i, rowMass117 oneN117 x i) = 0) :
    witness117 oneN117 (jump116 (theta116 d (q-1))) ((q:ℝ)-1) d x := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have ht := theta_neg116 (by omega : 2 ≤ q-1) (by omega : q-1 ≤ d)
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  exact witness_of117 one_sym117 (one_degree117 hq) hD (by linarith only [H.dp,H.many])
    (H.theta116_small.1.trans H.theta116_small.2) (le_refl 0)
    (by rw [mul_zero]; positivity) hx (one_cross_zero117 _ hz) (one_tensor117 hq ht.le)

theorem witness_two117 (x : Cell q → Cell q → ℝ) (hx : ∀ i j, x i j = x j i)
    (hz : (∑ i, rowMass117 twoN117 x i) = 0) :
    witness117 twoN117 (pairJump117 (theta116 d (q-1))) (((q:ℝ)-1)^2) d x := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have ht := theta_neg116 (by omega : 2 ≤ q-1) (by omega : q-1 ≤ d)
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  exact witness_of117 two_sym117 (two_degree117 hq) (by positivity)
    (by linarith only [H.dp,H.many]) (H.theta116_small.1.trans H.theta116_small.2)
    zero_le_one (by rw [mul_one]; exact H.room117) hx (two_cross_one117 _ hz)
    (two_tensor117 hq ht.le)

end Scale
end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.room117
#print axioms PaperB.Overlap107.Scale.witness_one117
#print axioms PaperB.Overlap107.Scale.witness_two117
