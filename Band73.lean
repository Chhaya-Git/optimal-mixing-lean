module
public import Graph72

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Error73
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 PaperB.Network
variable {n d : ℕ} {ℓ x : ℝ}


variable {q : ℕ} {w : ℝ}

def lower (ℓ w : ℝ) := ℓ-2*log ℓ-w
def deg (w : ℝ) := max (10^36) (max (4*w) (exp ((startSize (2*exp w))^100)))

lemma window (hw : 0 ≤ w) (h : deg w ≤ ℓ) (he : exp ℓ = (d:ℝ)) (hs : (d:ℝ)^6 ≤ n)
    (hq : 0 < q) (hl : lower ℓ w ≤ (d:ℝ)/q) (hu : (d:ℝ)/q ≤ RangeF50.limit ℓ) :
    Window n d q ℓ (2*exp w) := by
  obtain ⟨h₁,h₂,h₃⟩ := (show 10^36 ≤ ℓ ∧ 4*w ≤ ℓ ∧ exp ((startSize (2*exp w))^100) ≤ ℓ by
    simpa only [deg,max_le_iff] using h)
  have hp : 0 < ℓ := by linarith only [h₁]
  have hd : 1 ≤ (d:ℝ) := by linarith only [he,h₁,add_one_le_exp ℓ]
  have hh : Data n d ℓ := ⟨h₁,he,(pow_le_pow_right₀ hd (by decide : 2 ≤ 6)).trans hs⟩
  have ho : ℓ/2 ≤ (d:ℝ)/q := by
    unfold lower at hl
    linarith only [h₂,hl,(DensityM50.logarithm hh).2,hp]
  have hc : (q:ℝ)*ℓ ≤ 2*d := by
    linarith only [(le_div_iff₀ (by positivity : 0 < (q:ℝ))).mp ho]
  refine ⟨h₁,he,hs,hq,hu,ho,by linarith only [hw,Real.add_one_le_exp w],?_,
    (Real.le_log_iff_exp_le hp).mpr h₃⟩
  have hb : -(d:ℝ)/q ≤ -ℓ+2*log ℓ+w := by
    unfold lower at hl
    rw [neg_div]
    linarith only [hl]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (Nat.cast_nonneg _)).trans ?_
  rw [exp_add,exp_add,exp_neg,he,two_mul,exp_add,exp_log hp]
  have hpos := hh.hd
  field_simp
  linarith only [hc]
#print axioms window

end Error73
