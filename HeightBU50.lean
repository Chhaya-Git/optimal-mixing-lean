module
public import NearBU50

@[expose] public section

/-! A common dyadic height for vectors whose nonzero entries exceed the lower cutoff. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50 ScopeH50
namespace HeightBU50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {σ : ℝ} {i j : ℤ}

structure Height (d k : ℕ) (ℓ : ℝ) : Prop where
  min : ℓ^24 ≤ k
  low : √(d:ℝ) ≤ k*ℓ^2
  high : k*ℓ^2 ≤ 2*√(d:ℝ)
  large : 3 ≤ k
  top : k ≤ d

variable (H : Data n d ℓ)
include H

theorem choose : ∃ k, Height d k ℓ := by
  have hp := H.hℓ
  have hl : 1 ≤ ℓ := by linarith [H.hl]
  have hs : ℓ^26 ≤ √(d:ℝ) := by
    have hu : 10^6*ℓ^52 ≤ d := H.log ▸ MarginU50.power H.min (by decide : 52 ≤ 100)
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul,show 26*2=52 by decide]
    linarith only [hu,show 0 ≤ ℓ^52 by positivity]
  let k := ⌈√(d:ℝ)/ℓ^2⌉₊
  have hk : ℓ^24 ≤ √(d:ℝ)/ℓ^2 :=
    (le_div_iff₀ (by positivity)).mpr (by rw [← pow_add];exact hs)
  have ht : ℓ^24 ≤ k := hk.trans (Nat.le_ceil _)
  refine ⟨k,ht,(div_le_iff₀ (by positivity)).mp (Nat.le_ceil _),?_,?_,?_⟩
  · have hh : (k:ℝ) ≤ 2*(√(d:ℝ)/ℓ^2) := by
      linarith only [hk,one_le_pow₀ (n:=24) hl,
        Nat.ceil_lt_add_one (by positivity : 0 ≤ √(d:ℝ)/ℓ^2)]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq (by field_simp)
  · exact_mod_cast (show 3 ≤ (k:ℝ) by linarith [H.hl,le_self_pow₀ hl (by decide : 24≠0)])
  apply Nat.ceil_le.mpr
  refine (div_le_self (by positivity) (one_le_pow₀ hl)).trans ?_
  rw [Real.sqrt_le_iff]
  exact ⟨H.hd.le,le_self_pow₀ (by linarith [H.high]) (by decide)⟩

lemma reserve (h : Height d k ℓ) :
    4096*(k:ℝ)*ℓ + 40000*((d:ℝ)/ℓ^4/k) ≤ √(d:ℝ)/10000 := by
  have hd := H.hd
  have hp := H.hℓ
  have hk : 0 < k := by have := h.large;omega
  have hh : ((d:ℝ)/ℓ^4/k) ≤ √(d:ℝ)/ℓ^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h.low (sqrt_nonneg (d:ℝ)),Real.sq_sqrt hd.le]
  have hh' : √(d:ℝ)/ℓ^2 ≤ √(d:ℝ)/ℓ :=
    div_le_div_of_nonneg_left (by positivity) hp (le_self_pow₀ (by linarith [H.hl]) (by decide))
  have h₁ : (k:ℝ)*ℓ ≤ 2*√(d:ℝ)/ℓ := (le_div_iff₀ hp).mpr (by linarith only [h.high])
  have h₂ : 50000*(√(d:ℝ)/ℓ) ≤ √(d:ℝ)/10000 := by
    field_simp
    linarith [H.min]
  rw [mul_div_assoc] at h₁
  linarith only [hh,hh',h₁,h₂,show 0 ≤ √(d:ℝ)/ℓ by positivity]

end HeightBU50
#print axioms HeightBU50.reserve
