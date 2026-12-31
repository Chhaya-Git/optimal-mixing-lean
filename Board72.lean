module
public import Price72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


structure Board (A ℓ d n X : ℝ) extends Giant A ℓ where
  huge : 10^6 * ℓ^4 ≤ d
  wide : d^6 ≤ n
  few : d*X ≤ n

namespace Board
variable (g : Board A ℓ d n X)
include g
lemma high : ℓ ≤ d :=
  (le_self_pow₀ g.hl (by decide : 4 ≠ 0)).trans
    ((le_mul_of_one_le_left (by have := g.pos; positivity) (by norm_num : (1:ℝ) ≤ 10^6)).trans g.huge)
lemma hp : 1 ≤ d := g.hl.trans g.high
lemma hd : 0 < d := zero_lt_one.trans_le g.hp
lemma hn : 0 < n := (show 0 < d^6 by have := g.hd; positivity).trans_le g.wide

lemma le_n {i : ℕ} (hi : i ≤ 6) : d^i ≤ n :=
  (pow_le_pow_right₀ g.hp hi).trans g.wide
lemma radius : (d+1)^2 ≤ 4*d^2 := by
  linarith only [pow_le_pow_left₀ (by have := g.hp;positivity)
    (show d+1 ≤ 2*d by linarith only [g.hp]) 2]
lemma disc : d*(d+1)^2 ≤ 4*d^3 := by
  linarith only [mul_le_mul_of_nonneg_left g.radius g.hd.le]
lemma bulk : d*(d+1)^3 ≤ 8*d^4 := by
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by have := g.hp;positivity) (show d+1 ≤ 2*d by linarith only [g.hp]) 3) g.hd.le]

end Board

end Explicit72
