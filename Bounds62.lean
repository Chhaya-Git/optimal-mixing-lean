module
public import Support62

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Cut62
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61
variable {a w u r ℓ m C₀ P : ℝ}

lemma scale_sq (ha : 0 < a) (hu : 0 ≤ u) (hl : 0 ≤ ℓ) (h₀ : 0 ≤ d)
    (hc : a ≤ L) (h : a*u ≤ (9+9*w)*L)
    (he : C₀^2 * ((ℓ*L^2+(9+9*w)*L)*ℓ) ≤ d^2) :
    a*C₀*√((ℓ+u/a)*ℓ) ≤ d := by
  apply le_of_sq_le_sq _ h₀
  rw [mul_pow,mul_pow, Real.sq_sqrt (by positivity)]
  have e : a^2 * ((ℓ+u/a)*ℓ) ≤ (ℓ*L^2+(9+9*w)*L)*ℓ := by
    rw [←mul_assoc, mul_add,show a^2 * (u/a) = a*u by field_simp,mul_comm (a^2)]
    exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (by nlinarith) hl) h) hl
  exact le_trans (le_of_eq (by ring) |>.trans (mul_le_mul_of_nonneg_left e (sq_nonneg C₀))) he

omit [Fintype V] in
lemma choose (hL : 0 < L) (_hm : 0 ≤ m) (hw : 0 ≤ w) (p : V → ℝ)
    (hv : ∀ x, p x ^2 ≤ L)
    (hr : ∀ x, p x ^2 * (m/2-w) ≤ L) :
    ∃ a, 0 < a ∧ a ≤ L ∧ a*(2*m+w) ≤ (9+9*w)*L ∧ ∀ x, p x ^2 ≤ a := by
  by_cases k : m ≤ 4*w+4
  · exact ⟨L,hL,le_rfl,by rw [mul_comm];exact mul_le_mul_of_nonneg_right (by linarith) hL.le,hv⟩
  have hm' : 0 < m := by linarith
  refine ⟨4*L/m,by positivity,(div_le_iff₀ hm').2 ?_,?_,?_⟩
  · nlinarith
  · rw [div_mul_eq_mul_div,div_le_iff₀ hm']
    have hw' := mul_le_mul_of_nonneg_left (show 4*w ≤ m by linarith) hL.le
    linarith only [hw',show 0 ≤ w*L*m by positivity]
  intro x
  rw [le_div_iff₀ hm']
  linarith only [hr x,mul_le_mul_of_nonneg_left (show 4*w ≤ m by linarith) (sq_nonneg (p x))]

end Cut62
