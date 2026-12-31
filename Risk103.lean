module
public import Simple103
public import Bounds73
public import Risk73

@[expose] public section
noncomputable section
open scoped Classical
open Finset Real PaperB EnsembleY50
namespace BandSimple103
set_option maxHeartbeats 1900000
variable {V : Type*} [Fintype V] {n d : ℕ} {ℓ : ℝ}

def good (G : Network V) := GeometryG50.simple G ∧ GeometryG50.bounded G 5

def price (n d : ℕ) := SizeG50.cost n d 4 2 + SizeG50.cost n d 24 6

theorem probability (H : ScopeH50.Data (Fintype.card V) d ℓ) :
    uniform d (fun G : Network V => ¬good G) ≤ price (Fintype.card V) d :=
  (UnionH50.two d (fun _ h => not_and_or.mp h)).trans
    (add_le_add (GeometryG50.local_bound H) (GeometryG50.five H))

/-- The radius-two witness with six extra edges contributes d³⁰/n⁵.
The size assumption absorbs four powers of d⁶/n. -/
theorem final_cost (H : ScopeH50.Data n d ℓ) (hs : (d:ℝ)^6 ≤ n) :
    420023*(d:ℝ)^5*ℓ^2/n + price n d + (10^10*(d:ℝ)^4/n + 2*d*ℓ^13/n) ≤
      10^110*(d:ℝ)^6/n := by
  have hn := H.hn
  have hd := Error73.Price.hp H
  have h₂ : ℓ^2 ≤ (d:ℝ) := (pow_le_pow_right₀
    (show 1 ≤ ℓ by linarith only [H.hl]) (by decide : 2 ≤ 13)).trans
      ((Allowance50.wide H.min).trans_eq H.log)
  have h₆ : SizeG50.cost n d 24 6 ≤ 10^106 * (d:ℝ)^6/n := by
    have h₂₄ : (d:ℝ)^24 ≤ (n:ℝ)^4 := by
      rw [show 24 = 6*4 by decide,pow_mul]
      exact pow_le_pow_left₀ (by positivity) hs 4
    unfold SizeG50.cost EdgesG50.scale
    norm_num
    field_simp
    linarith only [h₂₄,show 0 ≤ (d:ℝ)^24 by positivity]
  unfold price
  refine (add_le_add (add_le_add le_rfl (add_le_add le_rfl h₆))
    (add_le_add le_rfl (Error73.Price.short H))).trans ?_
  unfold SizeG50.cost EdgesG50.scale
  norm_num
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (d:ℝ)^5 by positivity),
    pow_le_pow_right₀ hd (by decide : 2 ≤ 6), pow_le_pow_right₀ hd (by decide : 4 ≤ 6),
    show 0 ≤ (d:ℝ)^6 by positivity]

end BandSimple103
#print axioms BandSimple103.probability
#print axioms BandSimple103.final_cost
