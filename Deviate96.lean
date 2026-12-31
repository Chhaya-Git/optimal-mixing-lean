module
public import Centred45
public import Joint95

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset
variable {V : Type*} [Fintype V] {G : Network V} {d : ℝ}

/-- A neighbourhood sum larger than t has centred deviation at least t/2. -/
theorem deviate96 (hc : Centred45.residual G d) (f : V → ℝ)
    {t b : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (hb : ∑ x, (f x)^2 ≤ b)
    (hm : (d/Fintype.card V)*(∑ x, f x) ≤ t/2) :
    ((univ.filter fun x => t < ∑ y ∈ G.nb x, f y).card:ℝ) ≤ 400*d*b/t^2 := by
  let T := univ.filter fun x => t < ∑ y ∈ G.nb x, f y
  let r := fun x => (∑ y ∈ G.nb x, f y) - (d/Fintype.card V)*(∑ y, f y)
  have h₁ : (∑ _x ∈ T, (t/2)^2) ≤ ∑ x ∈ T, (r x)^2 := by
    apply sum_le_sum
    intro x hx
    have hx' := (mem_filter.mp hx).2
    exact pow_le_pow_left₀ (by positivity) (by unfold r; linarith only [hm,hx']) _
  have h₂ := h₁.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun x _ _ => sq_nonneg (r x))).trans ((hc f).trans
      (mul_le_mul_of_nonneg_left hb (by positivity))))
  rw [sum_const, nsmul_eq_mul] at h₂
  change (T.card:ℝ) ≤ _
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₂]

/-- Few vertices see more than d/ℓ² neighbours in the exceptional set. -/
theorem deviate96_set [Nonempty V] (hc : Centred45.residual G d) (W : Finset V)
    {ℓ : ℝ} (hd : 0 < d) (hl : 0 < ℓ)
    (hw : (W.card:ℝ) ≤ (Fintype.card V:ℝ)/(2*ℓ^2)) :
    ((univ.filter fun x => d/ℓ^2 < ((G.nb x ∩ W).card:ℝ)).card:ℝ) ≤
      400*ℓ^4*(W.card:ℝ)/d := by
  let f := fun y => if y ∈ W then (1:ℝ) else 0
  have hsum (U : Finset V) : (∑ y ∈ U, f y) = ((U ∩ W).card:ℝ) := by
    unfold f
    rw [← sum_filter, show U.filter (· ∈ W) = U ∩ W by ext; simp]
    simp
  have hb : ∑ y, (f y)^2 ≤ (W.card:ℝ) := by
    have h (y : V) : (f y)^2 = f y := by unfold f; split <;> norm_num
    simp only [h, hsum, univ_inter, le_refl]
  have hm : (d/Fintype.card V)*(∑ y, f y) ≤ d/ℓ^2/2 := by
    have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    rw [hsum, univ_inter]
    apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ d/Fintype.card V)).trans_eq
    field_simp
  have h := deviate96 hc f hd.le (by positivity : 0 < d/ℓ^2) hb hm
  simp only [hsum] at h
  apply h.trans_eq
  field_simp

end PaperB.Redraw93
#print axioms PaperB.Redraw93.deviate96
#print axioms PaperB.Redraw93.deviate96_set
