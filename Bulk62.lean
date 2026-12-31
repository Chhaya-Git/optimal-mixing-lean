module
public import Bounds62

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

def total (G : Network V) (p : V → ℝ) (x : V) := ∑ y ∈ G.nb x, p y^2

/-- Restrict to the nonexceptional rows, where the maximum input weight
times the largest weighted sum has a uniform bound. -/
theorem bulk (js : JS G ℓ C₀ r) (hr : 0 ≤ r) (hc : 0 ≤ C₀) (hl : 0 ≤ ℓ)
    (hL : 0 < L) (hm : 0 ≤ m) (hw : 0 ≤ w)
    (hp : ∀ x, p x ^2 ≤ L) (hrow : ∀ x, row G p x ≤ L)
    (hx : ∀ x ∉ X, |total G p x - m| ≤ m/2+w)
    (hd : 0 ≤ d) (he : C₀^2 * ((ℓ*L^2+(9+9*w)*L)*ℓ) ≤ d^2) (f : V → ℝ) :
    -d * (∑ x, f x ^ 2) ≤ Q (adj (cut G X) p) f := by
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
    change m/2-w ≤ total G p x
    linarith [(abs_le.mp (hx x g)).1]
  obtain ⟨l,hl',hl₀,hu,hb⟩ := choose hL hm hw _ (fun x => (a x).trans (hp x)) b
  have hu₀ : 0 ≤ 2*m+w := by positivity
  rw [cut_form]
  refine le_trans
    (mul_le_mul_of_nonneg_right (neg_le_neg (scale_sq hl' hu₀ hl hd hl₀ hu he))
       (sum_nonneg fun _ _ => sq_nonneg _))
    (apply_JS js hl hr hc hl' hu₀ hb ?_ f)
  intro x hx₀
  have gx : x ∉ X := fun g => hx₀ (by simp [Pale61.restrict,g])
  refine le_trans (sum_le_sum fun y _ => a y) ?_
  change total G p x ≤ 2*m+w
  linarith [(abs_le.mp (hx x gx)).2]

end Cut62
