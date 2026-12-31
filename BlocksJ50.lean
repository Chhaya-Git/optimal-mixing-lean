module
public import PaletteJ50

@[expose] public section

/-! An integral choice of block size and number of rounds on the required scale. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50 RangeF50 RegimeF50
namespace BlocksJ50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m J : ℕ} {ℓ β p r s : ℝ}
open DensityM50 PaletteJ50

def block (d : ℕ) := 4*d^2
def length (n d : ℕ) (ℓ : ℝ) := ⌈(n:ℝ)/(16*d^3*ℓ^13)⌉₊

variable (H : Data n d ℓ)
include H

lemma positive : 0 < length n d ℓ := by
  have hn := H.hn
  have hp := H.hℓ
  have hd := H.hd
  exact Nat.ceil_pos.mpr (by positivity)

lemma payment : 4*exp ℓ^2 ≤ (block d:ℝ) := by
  rw [H.log,block]
  push_cast
  exact le_rfl

lemma upper : (↑(4*block d*(length n d ℓ-1):ℕ):ℝ) ≤ n*fraction d ℓ := by
  have hn := H.hn
  have hp := H.hℓ
  have hd := H.hd
  have hv : (length n d ℓ:ℝ) < (n:ℝ)/(16*d^3*ℓ^13)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [Nat.cast_mul,Nat.cast_sub (positive H),block,fraction]
  push_cast
  field_simp at hv ⊢
  linarith only [hv]

lemma lower : (n:ℝ)/length n d ℓ ≤ 16*d^3*ℓ^13 := by
  have hp := H.hℓ
  have hd := H.hd
  have hv : (n:ℝ)/(16*d^3*ℓ^13) ≤ length n d ℓ := Nat.le_ceil _
  rw [div_le_iff₀ (Nat.cast_pos.mpr (positive H))]
  exact ((div_le_iff₀ (by positivity)).mp hv).trans_eq (mul_comm _ _)

theorem regime (hs : (d:ℝ)^6 ≤ n) (hc : PresetF50.T 20 ≤ ℓ) :
    Regime n d (palette d ℓ) (block d) (length n d ℓ) ℓ 20 :=
  ⟨H.min,H.log,hs,colors H,PaletteJ50.upper H,by linarith [(high H).1,PaletteJ50.lower H],
    by norm_num,window H,hc,BlocksJ50.upper H⟩

end BlocksJ50
#print axioms BlocksJ50.regime
#print axioms BlocksJ50.lower
