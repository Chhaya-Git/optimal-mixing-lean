module
public import Plan71

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Scale71
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Moment70
variable {G : Network V} {A B S T : Finset V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}

namespace Shape
variable (h : Shape n d ℓ L v)
include h

lemma small_degree : 100000*ℓ^3 ≤ d := by
  nlinarith only [h.big,show ℓ^3 ≤ ℓ^4 from pow_le_pow_right₀
    (by linarith [h.hl]) (by decide),show 0 ≤ ℓ^3 by have := h.hℓ;positivity]

lemma ample : (n:ℝ) ≤ d * (sites n d v L:ℝ) :=
  le_trans (le_mul_of_one_le_left h.hn.le (by linarith only [h.hl])) h.kLo

lemma exists_sites : 0 < sites n d v L := by
  by_contra! ht
  have z := Nat.eq_zero_of_le_zero ht
  have g := h.ample
  rw [z,Nat.cast_zero,mul_zero] at g
  exact h.hn.not_ge g

lemma count_sites : sites n d v L ≤ n := by
  have hu : ℓ^2 ≤ d := by
    nlinarith only [h.small_degree,show ℓ^2 ≤ ℓ^3 from pow_le_pow_right₀
      (by linarith [h.hl]) (by decide),sq_nonneg ℓ]
  apply Nat.cast_le (α:=ℝ) |>.mp
  exact le_of_mul_le_mul_left (h.kHi.trans
    ((mul_le_mul_of_nonneg_left hu h.hn.le).trans_eq (mul_comm _ _))) h.hd

lemma pHi : d * (order ℓ (sites n d v L):ℝ) ≤ 2*n*ℓ^3 := by
  have hl := h.hℓ
  have e := Nat.ceil_lt_add_one
    (show 0 ≤ (sites n d v L:ℝ)*ℓ by positivity)
  unfold order
  have hd : (d:ℝ) ≤ n*ℓ^3 := by
    exact h.toData.order.trans (le_mul_of_one_le_right h.hn.le (one_le_pow₀ (by linarith [h.hl])))
  linarith only [hd,mul_le_mul_of_nonneg_right h.kHi hl.le,mul_lt_mul_of_pos_left e h.hd]

lemma count_rows : order ℓ (sites n d v L) ≤ n := by
  have he : 2*ℓ^3 ≤ d := by
    linarith only [h.small_degree,show 0 ≤ ℓ^3 by have := h.hℓ;positivity]
  exact Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_left (h.pHi.trans
    (by linarith only [mul_le_mul_of_nonneg_left he h.hn.le])) h.hd)

lemma floor : (sites n d v L:ℝ)*L * (d:ℝ) ≤ n*v ∧
    n*v < ((sites n d v L:ℝ)+1)*L*d := by
  have hp := h.pos
  have hd := h.hd
  have hv : 0 < v := by linarith [h.lo,h.hℓ]
  have g := Nat.floor_le (show 0 ≤ (n:ℝ)*v/(d*L) by positivity)
  have e := Nat.lt_floor_add_one ((n:ℝ)*v/(d*L))
  unfold sites
  constructor
  · linarith only [(le_div_iff₀ (by positivity)).mp g]
  linarith only [(div_lt_iff₀ (by positivity)).mp e]

#print axioms floor
end Shape

end Scale71
