module
public import Graph71

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


theorem price (hl : 1 ≤ ℓ) (h : 0 ≤ L) (hr : 0 < r)
    (h₁ : 10^18*ℓ*L ≤ r) (h₂ : 10^18*ℓ*L ≤ r^2) :
    Stable65.Price ℓ 140000 (1024*ℓ) (70000*ℓ) 2 L r := by
  have he : 0 < ℓ := by linarith
  refine ⟨r/5,r/5,r/5,by positivity,by positivity,by positivity,?_,?_,?_,by linarith⟩
  · linarith only [h₂,sq_nonneg r]
  · have h₃ : L ≤ ℓ*L := le_mul_of_one_le_left h hl
    have h₄ := pow_le_pow_left₀ (by positivity) h₁ 2
    have h₅ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ℓ*L by positivity)
    have h₆ := pow_le_pow_left₀ h h₃ 2
    linarith only [h₂,h₃,h₄,h₅,h₆,sq_nonneg r]
  have h₄ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₅ := mul_le_mul_of_nonneg_right hl (show 0 ≤ ℓ*L^2 by positivity)
  linarith only [h₂,h₄,h₅,sq_nonneg r]

structure Giant (A ℓ : ℝ) : Prop where
  big : 10^24 ≤ A
  log : A^100 ≤ Real.log ℓ
  power : A^100 ≤ ℓ
namespace Giant
variable (h : Giant A ℓ)
include h

lemma major : 1 ≤ A := by linarith only [h.big]
lemma apos : 0 < A := by linarith only [h.big]
lemma mg {i j : ℕ} (hij : i ≤ j) : A^i ≤ A^j := pow_le_pow_right₀ h.major hij

lemma strong {i j : ℕ} (hij : i < j) : 10^24*A^i ≤ A^j :=
  (mul_le_mul_of_nonneg_right h.big (by have := h.apos; positivity)).trans
    ((pow_succ' _ _).symm.le.trans (h.mg hij))
lemma ample {i : ℕ} (hi : i < 100) : 10^24*A^i ≤ ℓ :=
  (h.strong hi).trans h.power
lemma hl : 1 ≤ ℓ := (one_le_pow₀ h.major).trans h.power
lemma pos : 0 < ℓ := by linarith only [h.hl]

lemma basic : 10^18*ℓ*(A/ℓ) ≤ A^2 := by
  have hℓ := h.pos
  field_simp
  nlinarith only [h.big]
#print axioms price
end Giant

end Explicit72
