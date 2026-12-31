module
public import Graph70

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


def unitCost (v L : ℝ) := exp (-v+2*L*v+8)
def sites (n d : ℕ) (v L : ℝ) : ℕ := ⌊(n:ℝ)*v/(d*L)⌋₊
def order (ℓ : ℝ) (k : ℕ) := ⌈(k:ℝ)*ℓ⌉₊

structure Shape (n d : ℕ) (ℓ L v : ℝ) extends Data n d ℓ where
  lower : 1/ℓ ≤ L
  upper : L ≤ 1/(10^8)
  lo : ℓ/2 ≤ v
  hi : v ≤ ℓ
  enough : 10^6*ℓ ≤ d * unitCost v L

namespace Shape
variable (h : Shape n d ℓ L v)
include h

lemma pos : 0 < L := lt_of_lt_of_le (by have := h.hℓ;positivity) h.lower
lemma big : 10^6 * ℓ^4 ≤ d := h.toData.large
lemma bound : 10^6*ℓ^4 ≤ n := h.big.trans h.toData.order

lemma kLo : 10^6*ℓ*n ≤ d*(sites n d v L:ℝ) := by
  have ho := h.toData.order
  have hp := h.pos
  have hd := h.hd
  have hn := h.hn
  have hl := h.hℓ
  have he : 10^6*ℓ*n+d ≤ d*((n:ℝ)*v/(d*L)) := by
    rw [show (d:ℝ)*(n*v/(d*L)) = n*v/L by field_simp]
    rw [le_div_iff₀ hp]
    have hj := mul_le_mul_of_nonneg_left h.upper (show 0 ≤ 10^6*ℓ*n+d by positivity)
    nlinarith only [hj,ho,mul_le_mul_of_nonneg_left h.lo hn.le,
      mul_le_mul_of_nonneg_right h.hl hn.le,hn]
  unfold sites
  linarith only [he,mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((n:ℝ)*v/(d*L))) hd]

lemma kHi : d*(sites n d v L:ℝ) ≤ n*ℓ^2 := by
  have hp := h.pos
  have hd := h.hd
  have hl := h.hℓ
  have hv : 0 < v := by linarith only [hl,h.lo]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)*v/(d*L))) hd.le)
  rw [show (d:ℝ)*(n*v/(d*L)) = n*v/L by field_simp,div_le_iff₀ hp]
  have hx := (div_le_iff₀ hl).mp h.lower
  nlinarith only [mul_le_mul_of_nonneg_left h.hi h.hn.le,
    mul_le_mul_of_nonneg_left hx (show 0 ≤ (n:ℝ)*ℓ by positivity)]
#print axioms kLo
end Shape

end Scale71
