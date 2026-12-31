module
public import PresetF50

@[expose] public section

/-! Primitive scalar hypotheses for the off-band empirical window. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50
namespace RegimeF50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m : ℕ} {ℓ β p r s : ℝ}
open RangeF50 PresetF50 DensityM50
variable {K : ℝ} {J : ℕ}

structure Regime (n d q m J : ℕ) (ℓ K : ℝ) : Prop where
  min : 10^36 ≤ ℓ
  degree : exp ℓ = (d:ℝ)
  size : (d:ℝ)^6 ≤ n
  colors : 0 < q
  off : (d:ℝ)/q ≤ limit ℓ
  lower : ℓ/2 ≤ (d:ℝ)/q
  pos : 1 ≤ K
  window : q*exp (-(d:ℝ)/q) ≤ K*ℓ
  large : T K ≤ ℓ
  budget : (↑(4*m*(J-1):ℕ):ℝ) ≤ (n:ℝ)*fraction d ℓ

namespace Regime
variable (H : Regime n d q m J ℓ K)
include H

lemma range : Range n d q ℓ := by
  have hq := H.colors
  have hd : 1 ≤ (d:ℝ) := by linarith [H.min,H.degree,add_one_le_exp ℓ]
  have hn : (d:ℝ)^2 ≤ n := (pow_le_pow_right₀ hd (by decide : 2 ≤ 6)).trans H.size
  have he : 1 ≤ (d:ℝ)/q := by linarith [H.lower,H.min]
  have hu : (q:ℝ) ≤ d := by simpa using (le_div_iff₀ (by positivity : 0 < (q:ℝ))).mp he
  exact ⟨⟨H.min,H.degree,hn⟩,H.size,hq,by exact_mod_cast (show (q:ℝ) ≤ 2*d by linarith),H.off⟩

lemma cap : 3200000*1024*(AtomBudget50.cap R)^2*q ≤ exp ℓ := by
  rw [H.degree]
  linarith only [(le_div_iff₀ H.range.hq).mp H.lower,
    mul_le_mul_of_nonneg_right (square H.pos H.large) H.range.hq.le]

lemma pins : ℓ*((↑(2*m*(J-1) : ℕ):ℝ)+1) ≤ n := by
  have ht : 2*m*(J-1) ≤ 4*m*(J-1) := by gcongr; norm_num
  have hp := H.range.data.hℓ
  have hu := ChoicesM50.pins H.range.data ((Nat.cast_le.mpr ht).trans H.budget)
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hp.le (by linarith [exp_pos ℓ] : 1 ≤ 1+exp ℓ))
    (by positivity)) hu

lemma off_data :
    InputsK50.Off n q (2*m*(J-1)) (threshold ℓ) (99/100) ℓ (1/400) 2000 := by
  have hb : B ≤ log ℓ := PresetF50.large H.pos H.large
  have ht : Frame45.ratio q ℓ = (d:ℝ)/q := by rw [Frame45.ratio,H.degree]
  have hh : (threshold ℓ:ℝ) ≤ ℓ/1000 := Nat.floor_le (by linarith [H.min])
  have hl : ℓ/1000 < (threshold ℓ:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨H.min,H.colors,?_,ht.symm ▸ H.lower,H.degree.symm ▸ H.size,H.pins,
    by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,hb⟩
  · rw [ht]
    exact H.off.trans (by unfold limit; linarith)
  · rw [ht]
    linarith [H.range.ratio,H.min]
  exact_mod_cast (show (threshold ℓ:ℝ) ≤ q by linarith [H.range.large,H.min])

end Regime
end RegimeF50
#print axioms RegimeF50.Regime.off_data
#print axioms RegimeF50.Regime.cap
