module
public import Input62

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

theorem apply_JS (js : JS G ℓ C₀ r) (hl : 0 ≤ ℓ) (hr : 0 ≤ r) (hc : 0 ≤ C₀) (ha : 0 < a)
    (hu : 0 ≤ u) (hp : ∀ x, p x ^2 ≤ a)
    (hrow : ∀ x, p x ≠ 0 → ∑ y ∈ G.nb x, p y ^ 2 ≤ u) (f : V → ℝ) :
    -(a*C₀*√((ℓ+u/a)*ℓ)) * (∑ x, f x ^ 2) ≤ Q (adj G p) f := by
  have h : ∀ x, 0 < masses p a x → ∑ y ∈ G.nb x, masses p a y ≤ ℓ+u/a := by
    intro x hx
    have nz : p x ≠ 0 := by intro he; simp [masses,he] at hx
    unfold masses
    rw [←sum_div]
    exact (div_le_div_of_nonneg_right (hrow x nz) ha.le).trans
      (le_add_of_nonneg_left (by assumption))
  have b := js (masses p a) (fun x => div_nonneg (sq_nonneg _) ha.le)
    (fun x => (div_le_one ha).2 (hp x)) _ (le_add_of_nonneg_right (div_nonneg hu ha.le))
    h (probe p f)
  rw [scale] at b
  have e := b.trans (sub_le_self _ (mul_nonneg hr (sq_nonneg _)))
  have g := (mul_le_mul_of_nonpos_left (cost ha p f)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sqrt_nonneg _))).trans e
  refine le_trans ?_ ((le_div_iff₀ (sq_pos_of_pos ha)).mp g)
  exact le_of_eq (by field_simp)

end Cut62
