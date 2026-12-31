module
public import WindowZ50

@[expose] public section

/-! Bounds for the exponent of the restricted vacancy mean. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace HitZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
open WindowZ50

variable (H : Range n d q ℓ)
include H

lemma price {c r : ℝ} (hk : (q:ℝ)/5 ≤ k) (hc' : c ≤ 1)
    (hr : ℓ + (q:ℝ)/1000 ≤ r*((k:ℝ)-1)) :
    d*ceiling k q ℓ c/((k:ℝ)-1) ≤ c*((d:ℝ)/q)+r := by
  have hq := H.hq
  have hp := H.data.hℓ
  have hf : c*((d:ℝ)/q) ≤ ℓ := (mul_le_of_le_one_left (by positivity) hc').trans H.ratio
  have hs : d*slack ℓ ≤ (q:ℝ)/1000 := by
    unfold slack
    field_simp
    linarith only [H.order]
  have he : 0 < (k:ℝ)-1 := by linarith [H.large,H.data.hl]
  rw [div_le_iff₀ he,ceiling,mul_add,show (d:ℝ)*(c*k/q) = c*((d:ℝ)/q)*k by ring]
  linarith only [hf,hs,hr]

lemma near (hk : 99/100*(q:ℝ) ≤ k) :
    d*ceiling k q ℓ 1/((k:ℝ)-1) ≤ (d:ℝ)/q+3/1000 := by
  rw [← one_mul ((d:ℝ)/q)]
  exact price H (by linarith [H.hq]) le_rfl (by linarith [H.large,H.data.hl])

lemma far (hk : (q:ℝ)/5 ≤ k) :
    d*ceiling k q ℓ (999/1000)/((k:ℝ)-1) ≤ ℓ-ℓ/2000 := by
  refine (price H hk (by norm_num) (r:=1/50) ?_).trans ?_
  · linarith [H.large,H.data.hl]
  linarith [H.ratio,H.data.hl]

end HitZ50
#print axioms HitZ50.near
#print axioms HitZ50.far
