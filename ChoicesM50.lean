module
public import DensityM50

@[expose] public section

/-! Choose the integer density and check the number of possible pins. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open IncludeI50 SpansI50
namespace ChoicesM50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n m h s j : ℕ} {ℓ p a b u t : ℝ}

open SparseM50 DensityM50

def threshold (ℓ : ℝ) : ℕ := ⌈2*ℓ/log ℓ⌉₊

variable (H : Data n d ℓ)
include H

lemma params : Params d (threshold ℓ) (fraction d ℓ) := by
  have hp := H.hℓ
  have hu : 0 < log ℓ := by linarith [(logarithm H).1]
  refine DensityM50.params H ((div_le_iff₀ hu).mp (Nat.le_ceil _)) ?_
  have hd : 2*ℓ/log ℓ ≤ 2*ℓ := div_le_self (by positivity) (logarithm H).1
  have hs : (threshold ℓ:ℝ) < 2*ℓ/log ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  nlinarith [H.hl]

lemma pins (hs : (m:ℝ) ≤ (n:ℝ)*fraction d ℓ) :
    ℓ*(1+exp ℓ)*((m:ℝ)+1) ≤ n := by
  have hp := H.hℓ
  have hd := H.hd
  have hn := H.hn
  have hl : 4*ℓ ≤ (d:ℝ) := by
    linarith only [H.large,le_self_pow₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 4 ≠ 0),hp]
  have ha : 2*ℓ*d ≤ (n:ℝ)/2 := by
    linarith only [H.graph,mul_le_mul_of_nonneg_right hl hd.le]
  have hb : 2*ℓ*d*((n:ℝ)*fraction d ℓ) ≤ (n:ℝ)/2 := by
    unfold fraction
    field_simp
    linarith [le_self_pow₀ (by linarith [H.hl] : 1 ≤ ℓ) (by decide : 12 ≠ 0),H.hl]
  rw [H.log]
  have ht : ℓ*(1+(d:ℝ)) ≤ 2*ℓ*d := by
    nlinarith [H.high,H.hl]
  refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (m:ℝ)+1)) ?_
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*ℓ*d)]

omit H in
theorem probability (H : Data (Fintype.card V) d ℓ) :
    uniform d (fun G : Network V =>
      ¬small (2*threshold ℓ) (fraction d ℓ) G) ≤ 2*d*ℓ^13/Fintype.card V := by
  refine (SparseM50.probability (Nat.cast_pos.mp H.hd) (TinyM50.order H)
    (params H) le_rfl).trans_eq ?_
  unfold fraction
  have hd := H.hd
  have hp := H.hℓ
  have hn := H.hn
  field_simp

end ChoicesM50
#print axioms ChoicesM50.pins
#print axioms ChoicesM50.probability
