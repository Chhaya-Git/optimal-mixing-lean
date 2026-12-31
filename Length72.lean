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


open PresetF50 RegimeF50
variable {N Q D m J : ℕ} {K : ℝ}
def steps (N D : ℕ) (ℓ : ℝ) := ⌊(N:ℝ)/(16*D^3*ℓ^13)⌋₊+1
def coef (n q d ℓ J : ℝ) :=
  (n*Real.log q/J+2)*(1+((20 * √d/(10000*ℓ)+1/10^10)/Allowance50.cutoff n d ℓ)*J)/(1/10^10)

theorem steps_bound (h : Data N D ℓ) (hh : (D:ℝ)^6 ≤ N) :
    (N:ℝ) ≤ 16*(steps N D ℓ:ℝ)*D^3*ℓ^13 ∧
    (steps N D ℓ:ℝ)*D^3*ℓ^13 ≤ N := by
  have hd := h.hd
  have hp := h.hℓ
  have hn := h.hn
  let x := (N:ℝ)/(16*D^3*ℓ^13)
  have hm : 0 < 16*(D:ℝ)^3*ℓ^13 := by positivity
  have hf := (le_div_iff₀ hm).mp (Nat.floor_le (show 0 ≤ x by unfold x;positivity))
  have he := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one x)
  have hl : 2*(D:ℝ)^3*ℓ^13 ≤ N := by
    have ha : 2*(D:ℝ)^4 ≤ D^6 := by
      have hb : 2 ≤ (D:ℝ)^2 := by nlinarith only [h.high,h.hl]
      linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (D:ℝ)^4 by positivity)]
    have hb := (Allowance50.wide h.min).trans_eq h.log
    linarith only [ha,hh,mul_le_mul_of_nonneg_left hb (show 0 ≤ (D:ℝ)^3 by positivity)]
  change (N:ℝ) ≤ 16*(↑(⌊x⌋₊+1 : ℕ):ℝ)*D^3*ℓ^13 ∧ (↑(⌊x⌋₊+1 : ℕ):ℝ)*D^3*ℓ^13 ≤ N
  push_cast
  constructor <;> linarith only [hf,he,hl,hn]

theorem budget (h : Data N D ℓ) :
    (↑(4*(4*D^2)*(steps N D ℓ-1):ℕ):ℝ) ≤ N*DensityM50.fraction D ℓ := by
  have hd := h.hd
  have hp := h.hℓ
  have hn := h.hn
  have hm : 0 < 16*(D:ℝ)^3*ℓ^13 := by positivity
  have hf := (le_div_iff₀ hm).mp (Nat.floor_le
    (show 0 ≤ (N:ℝ)/(16*D^3*ℓ^13) by positivity))
  unfold DensityM50.fraction steps
  rw [Nat.add_sub_cancel]
  push_cast
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hf]
#print axioms budget

end Explicit72
