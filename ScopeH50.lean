module
public import WitnessH50

@[expose] public section

/-! Uniform lower bound on the switching rate for all supports
of size at most nℓ³/d. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace ScopeH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

def scale (n d : ℕ) (ℓ : ℝ) := (n:ℝ)*ℓ/d
def size (n d : ℕ) (ℓ : ℝ) := scale n d ℓ * ℓ

structure Data (n d : ℕ) (ℓ : ℝ) : Prop where
  min : 10^36 ≤ ℓ
  log : exp ℓ = (d:ℝ)
  graph : (d:ℝ)^2 ≤ n

namespace Data
variable (D : Data n d ℓ)
include D

lemma hl : 1000 ≤ ℓ := by linarith [D.min]
lemma hℓ : 0 < ℓ := by linarith [D.min]
lemma large : 10^6 * ℓ^4 ≤ d := D.log ▸ MarginU50.power D.min (by decide : 4 ≤ 100)
lemma high : ℓ ≤ d := by linarith [Real.add_one_le_exp ℓ,D.log]
lemma hd : 0 < (d:ℝ) := by linarith [D.high,D.hl]
lemma order : (d:ℝ) ≤ n := (le_self_pow₀ (by linarith [D.high,D.hl])
  (by decide : 2 ≠ 0)).trans D.graph
lemma hn : 0 < (n:ℝ) := D.hd.trans_le D.order
lemma scale_one : 1 ≤ scale n d ℓ := by
  rw [scale,le_div_iff₀ D.hd,one_mul]
  exact D.order.trans (le_mul_of_one_le_right D.hn.le (by linarith [D.hl]))
lemma small : scale n d ℓ ≤ size n d ℓ :=
  le_mul_of_one_le_right (by linarith [D.scale_one]) (by linarith [D.hl])
lemma size_one : 1 ≤ size n d ℓ := D.scale_one.trans D.small

lemma price : n*exp (-ℓ) ≤ size n d ℓ := by
  rw [exp_neg,D.log,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right D.hn.le (by linarith [D.hl])) D.hd.le).trans D.small

lemma lower (h : (m:ℝ) ≤ ℓ * size n d ℓ) :
    (1-1/ℓ)*((d:ℝ)/n) ≤ ExchangeZ50.rate n d m := by
  refine RateZ50.lower (Nat.cast_pos.mp D.hn) (Nat.cast_pos.mp D.hd) ?_
    ((div_le_one D.hℓ).mpr (by linarith [D.hl]))
  have h₁ : (3*(d:ℝ)+4)*d ≤ 7*(n:ℝ) := by
    linarith only [D.graph,D.order]
  have h₂ : 8*ℓ + 2*ℓ^4 ≤ (d:ℝ) := by
    linarith only [D.large,D.hℓ,le_self_pow₀ (by linarith [D.hl] : 1 ≤ ℓ)
      (by decide : 4 ≠ 0)]
  have hd := D.hd
  have hn := D.hn
  have hl := D.hℓ
  unfold size scale at h
  field_simp at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ hl.le,mul_le_mul_of_nonneg_left h₂ hn.le,
    mul_le_mul_of_nonneg_left h hl.le]

end Data
end ScopeH50
#print axioms ScopeH50.Data.lower
