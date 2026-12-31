module
public import PermutationBV50

@[expose] public section

/-! Numerical margins for conditioning on the outside histogram. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace BudgetBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open RowBV50

def tilt (ℓ : ℝ) := 1/ℓ^14

def bound (n : ℕ) (ℓ : ℝ) := (n:ℝ)/ℓ^28

def cap (d : ℕ) (ℓ : ℝ) := √(d:ℝ)*ℓ^12

variable (H : Range n d q ℓ)
include H

lemma tolerance {x : ℝ} (hx : |x| ≤ cap d ℓ) :
    |tilt ℓ/√(d:ℝ)*x| ≤ 1/100 := by
  have hl := H.data.hℓ
  have hd := H.data.hd
  rw [abs_mul,abs_of_nonneg (by unfold tilt;positivity : 0 ≤ tilt ℓ/√(d:ℝ))]
  refine (mul_le_mul_of_nonneg_left hx (by unfold tilt;positivity : 0 ≤ tilt ℓ/√(d:ℝ))).trans ?_
  unfold tilt cap
  field_simp
  linarith [H.data.hl,le_self_pow₀ (by linarith [H.data.hl] : 1 ≤ ℓ) (by decide : 2≠0)]

lemma limit : 4*tilt ℓ*ℓ^6 ≤ 1/1000 := by
  have hl := H.data.hℓ
  unfold tilt
  field_simp
  linarith [H.data.min,le_self_pow₀ (by linarith [H.data.hl] : 1 ≤ ℓ) (by decide : 8≠0)]

lemma variance {s : ℕ} (hs : (n:ℝ) ≤ 2*s) (hr : (s:ℝ)*x ≤ 1024*n) :
    tilt ℓ^2*x ≤ 1/100 := by
  have hl := H.data.hℓ
  have hp : 0 < (s:ℝ) := by linarith [H.data.hn]
  have he : x ≤ 2048 := le_of_mul_le_mul_left (by linarith only [hs,hr]) hp
  unfold tilt
  field_simp
  linarith [H.data.min,le_self_pow₀ (by linarith [H.data.hl] : 1 ≤ ℓ) (by decide : 28≠0)]

lemma floor : 100*PayBP50.floor n d ≤ bound n ℓ := by
  have hd := H.data.hd
  have hl := H.data.hℓ
  have hn := H.data.hn
  have hu : 10^6*ℓ^28 ≤ d := H.data.log ▸ MarginU50.power H.data.min (by decide : 28 ≤ 100)
  unfold PayBP50.floor bound
  field_simp
  linarith only [hu,hd,le_self_pow₀ (show 1 ≤ (d:ℝ) by linarith [H.data.high,H.data.hl])
    (by decide : 3≠0)]

lemma histogram (hm : n*d=2*m) (hi : Fintype.card I ≤ 9*d) (hs : k ≤ n) :
    ModeBE50.price I (k*d) ≤ 9*PayBP50.floor n d := by
  refine le_trans ?_ (PayBP50.price H hm hi)
  rw [SlotsBF50.budget,← hm,ModeBE50.price, ModeBE50.price]
  gcongr

end BudgetBV50
#print axioms BudgetBV50.histogram
