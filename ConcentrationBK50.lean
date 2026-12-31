module
public import BudgetBK50

@[expose] public section

/-! With high probability one can cover all monochromatic pairs by deleting at most n divided by log degree to the thirteenth power. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 RangeF50 CancelBG50
namespace ConcentrationBK50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k q : ℕ} {ℓ z a b c : ℝ}

open TailBJ50 BudgetBK50 DefectBJ50

lemma exponent (H : Range n d q ℓ) (hk : k ≤ 2*d) :
    loss n d k + 16*(n:ℝ)*d*tilt d ℓ^2 + tilt d ℓ*((k:ℝ)^2*d-n/ℓ^13)
      ≤ -(8*(d:ℝ)^2)-rate n d ℓ/100 := by
  have hp := H.data.hℓ
  have hd := H.data.hd
  have h₁ : 16*(n:ℝ)*d*tilt d ℓ^2 = rate n d ℓ/256 := by
    unfold tilt rate
    field_simp
    ring
  have h₂ : tilt d ℓ*(n/ℓ^13) = rate n d ℓ/64 := by
    unfold tilt rate
    field_simp
  have h₃ : tilt d ℓ*((k:ℝ)^2*d) ≤ (d:ℝ)^2 := by
    have hs : (k:ℝ) ≤ 2*d := by exact_mod_cast hk
    have he : 1 ≤ ℓ^13 := one_le_pow₀ (by linarith [H.data.hl])
    unfold tilt
    field_simp
    linarith only [pow_le_pow_left₀ (by positivity) hs 2,
      mul_le_mul_of_nonneg_left he (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  linarith only [h₁,h₂,h₃,budget H hk,BudgetBK50.scale H,square H,sq_nonneg (d:ℝ)]

theorem probability [Nonempty (Fin (PaletteBK50.count q))] (H : Range (Fintype.card V) d q ℓ) (h : Fintype.card V*d=2*m) :
    prob (fun e : Deals V d m =>
      (Fintype.card V:ℝ)/ℓ^13 < (defects (Fin (PaletteBK50.count q)) e:ℝ)) ≤
      exp (-(8*(d:ℝ)^2)-rate (Fintype.card V) d ℓ/100) := by
  have hh := PaletteBK50.fit H
  let I := Fin (PaletteBK50.count q)
  have hi : Admissible (Fintype.card I) d ℓ := by simpa [I] using hh
  have hs : 2*(Fintype.card I)^2 ≤ Fintype.card V := by simpa [I] using PaletteBK50.enough H
  have he : Fintype.card I ≤ 2*d := by simpa [I] using PaletteBK50.small H
  exact (TailBJ50.probability I (Nat.cast_pos.mp H.data.hd) h hi hs
    (BudgetBK50.positive H).1.le (BudgetBK50.positive H).2 _).trans
    (exp_le_exp.mpr (exponent H he))

end ConcentrationBK50
#print axioms ConcentrationBK50.probability
