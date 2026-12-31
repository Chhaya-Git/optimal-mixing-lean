module
public import Back65

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Stable65
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Rows63 Pale61 Cut62
variable {a w u r ℓ m C₀ P R t j : ℝ}
theorem mixed_bulk (g : Directed G N D h) (hh : 0 < h) (hz : 0 < z)
    (hz₁ : h * ((9+9*w)*L) ≤ z^2) (js : JS G ℓ C₀ r) (hr : 0 ≤ r) (hc : 0 ≤ C₀) (hl : 0 ≤ ℓ)
    (hL : 0 < L) (hm : 0 ≤ m) (hw : 0 ≤ w)
    (hp : ∀ x, p x ^2 ≤ L) (hrow : ∀ x, row N p x ≤ L)
    (hx₁ : ∀ x ∉ X, |total N p x - m| ≤ m/2+w)
    (hx : ∀ x ∉ X, |total G p x - m| ≤ m/2+w)
    (hd : 0 ≤ d) (he : C₀^2 * ((ℓ*L^2+(9+9*w)*L)*ℓ) ≤ d^2) (f : V → ℝ) :
    -(d+2*z) * (∑ x, f x ^ 2) ≤ Q (adj (cut N X) p) f := by
  have a (x : V) : Pale61.restrict X p x ^ 2 ≤ p x ^2 := by
    unfold Pale61.restrict
    split
    · simpa using sq_nonneg (p x)
    exact le_rfl
  have b (x : V) : Pale61.restrict X p x ^2 * (m/2-w) ≤ L := by
    by_cases g : x ∈ X
    · simpa [Pale61.restrict,g] using hL.le
    rw [Pale61.restrict,ite_eq_right g]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (p x))) (hrow x)
    change m/2-w ≤ total N p x
    linarith [(abs_le.mp (hx₁ x g)).1]
  obtain ⟨l,hl',hl₀,hu,hb⟩ := choose hL hm hw _ (fun x => (a x).trans (hp x)) b
  have hu₀ : 0 ≤ 2*m+w := by positivity
  have u₁ (x : V) (hn : Pale61.restrict X p x ≠ 0) :
      ∑ y ∈ G.nb x, Pale61.restrict X p y ^ 2 ≤ 2*m+w := by
    have gx : x ∉ X := fun g => hn (by simp [Pale61.restrict,g])
    refine le_trans (sum_le_sum fun y _ => a y) ?_
    change total G p x ≤ 2*m+w
    linarith [(abs_le.mp (hx x gx)).2]
  have a₁ (x : V) : row G (Pale61.restrict X p) x ≤ (9+9*w)*L := by
    by_cases k : Pale61.restrict X p x = 0
    · simpa [row,k] using (show 0 ≤ (9+9*w)*L by positivity)
    exact le_trans (mul_le_mul (hb x) (u₁ x k) (sum_nonneg fun _ _ => sq_nonneg _) hl'.le) hu
  have a₂ := reverse_dir g _ f a₁ hh hz hz₁
  have a₃ := le_trans
    (mul_le_mul_of_nonneg_right (neg_le_neg (scale_sq hl' hu₀ hl hd hl₀ hu he))
       (sum_nonneg fun _ _ => sq_nonneg _))
    (apply_JS js hl hr hc hl' hu₀ hb u₁ f)
  rw [cut_form]
  linarith only [a₂,a₃]

end Stable65
