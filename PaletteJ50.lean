module
public import Fraction50Replay

@[expose] public section

/-! An integral palette at the threshold belongs to a fixed empirical window. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50 RangeF50 RegimeF50
namespace PaletteJ50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m J : ℕ} {ℓ β p r s : ℝ}
def palette (d : ℕ) (ℓ : ℝ) := ⌈(d:ℝ)/limit ℓ⌉₊

variable (H : Data n d ℓ)
include H

lemma high : ℓ/2+1 ≤ limit ℓ ∧ limit ℓ ≤ ℓ := by
  obtain ⟨he,hf⟩ := DensityM50.logarithm H
  unfold limit
  constructor <;> linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),H.hl]

lemma pos : 0 < limit ℓ := by linarith [H.hl,(high H).1]

lemma colors : 0 < palette d ℓ := by
  have hp := pos H
  have hd := H.hd
  exact Nat.ceil_pos.mpr (by positivity)

lemma upper : (d:ℝ)/palette d ℓ ≤ limit ℓ := by
  have he := (div_le_iff₀ (pos H)).mp
    (show (d:ℝ)/limit ℓ ≤ palette d ℓ from Nat.le_ceil _)
  exact (div_le_iff₀ (Nat.cast_pos.mpr (colors H))).mpr (by rwa [mul_comm])

lemma lower : limit ℓ-1 ≤ (d:ℝ)/palette d ℓ := by
  have hp := pos H
  have hd := H.hd
  have he : (palette d ℓ:ℝ) < (d:ℝ)/limit ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu : limit ℓ ^ 2 ≤ (d:ℝ) := by
    have hs := pow_le_pow_left₀ hp.le (high H).2 2
    linarith only [hs,H.large,pow_le_pow_right₀ (by linarith [H.hl] : 1 ≤ ℓ)
      (by decide : 2 ≤ 4),sq_nonneg ℓ]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (colors H))).mpr
  apply le_of_mul_le_mul_right _ hp
  field_simp at he
  linarith only [hu,hp,mul_le_mul_of_nonneg_left he.le
    (by linarith [H.hl,(high H).1] : 0 ≤ limit ℓ-1)]

lemma window : palette d ℓ * exp (-(d:ℝ)/palette d ℓ) ≤ 20*ℓ := by
  have hp := H.hℓ
  have hd := H.hd
  have hq := (Nat.cast_pos (α:=ℝ)).mpr (colors H)
  have ht : ℓ/2 ≤ (d:ℝ)/palette d ℓ := by linarith [(high H).1,lower H]
  have he : -(d:ℝ)/palette d ℓ ≤ 2+2*log ℓ-ℓ := by
    rw [neg_div]
    have h := lower H
    unfold limit at h
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hq.le) ?_
  rw [exp_sub,exp_add,H.log,two_mul,exp_add,exp_log hp,show exp 2=exp 1*exp 1 by
    rw [← exp_add]; norm_num]
  have hu : exp 1*exp 1 ≤ 9 := by nlinarith [exp_one_lt_d9,exp_pos 1]
  field_simp
  linarith only [(le_div_iff₀ hq).mp ht,mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (palette d ℓ:ℝ)*ℓ by positivity),hd]

end PaletteJ50
#print axioms PaletteJ50.window
