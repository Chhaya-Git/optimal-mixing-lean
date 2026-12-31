module
public import Fibres89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84
variable {V T α : Type*} [Fintype V] [DecidableEq α]
variable (G : Network V) (d : ℕ) (τ : V → T) (c : V → α) (F : Finset V)

def labelMass (z : V) (i : α) :=
  rowMean G d τ z (fun y => if i = c y then 1 else 0)

def flexMass (z : V) (i : α) :=
  rowMean G d τ z (fun y => if y ∈ F then (if i = c y then 1 else 0) else 0)

theorem flex_nonneg (z : V) (i : α) : 0 ≤ flexMass G d τ c F z i := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp

theorem flex_le (z : V) (i : α) : flexMass G d τ c F z i ≤ labelMass G d τ c z i := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> simp

theorem label_sum [Fintype α] (hd : 0 < d) (reg : ∀ z, (G.nb z).card = d) (z : V) :
    ∑ i, labelMass G d τ c z i = 1 := by
  unfold labelMass
  rw [mean_sum]
  simpa using mean_one G d hd reg τ z

theorem outside_sum (hd : 0 < d) (reg : ∀ z, (G.nb z).card = d)
    (z : V) (R : Finset α) (B : Finset V)
    (ok : ∀ x, τ x = τ z → ∀ y ∈ G.nb x, (c y ∈ R ↔ y ∉ B)) :
    1 - ∑ i ∈ R, labelMass G d τ c z i =
      rowMean G d τ z (fun y => if y ∈ B then 1 else 0) := by
  unfold labelMass
  rw [mean_sum, sub_eq_iff_eq_add]
  nth_rw 1 [← mean_one G d hd reg τ z]
  have hadd (f g : V → ℝ) : rowMean G d τ z f + rowMean G d τ z g =
      rowMean G d τ z (fun y => f y + g y) := by
    simp only [rowMean,sum_add_distrib,add_div]
  rw [hadd]
  apply mean_congr
  intro x hx y hy
  by_cases hb : y ∈ B <;> simp [ok x hx y hy,hb]

theorem inside_sum (z : V) (R : Finset α) (B : Finset V) (hf : ∀ y ∈ F, y ∉ B)
    (ok : ∀ x, τ x = τ z → ∀ y ∈ G.nb x, (c y ∈ R ↔ y ∉ B)) :
    ∑ i ∈ R, flexMass G d τ c F z i =
      rowMean G d τ z (fun y => if y ∈ F then 1 else 0) := by
  unfold flexMass
  rw [mean_sum]
  apply mean_congr
  intro x hx y hy
  by_cases h : y ∈ F
  · simp [h,(ok x hx y hy).mpr (hf y h)]
  · simp [h]

/-- Independent vertex tests with probabilities computed from a directed
table. The two error terms follow from a single spectral assumption. -/
theorem graph_product [Nonempty V] [Fintype α] (Y B : Finset V) (R : V → Finset α)
    (reg : ∀ z, (G.nb z).card = d) (spec : Centred45.residual G d)
    (hY : unionsOf τ Y) (hf : ∀ y ∈ F, y ∉ B)
    (ok : ∀ z ∈ Y, ∀ x, τ x = τ z → ∀ y ∈ G.nb x, (c y ∈ R z ↔ y ∉ B))
    {Q m : ℕ} (hm : ∀ z ∈ Y, (R z).card = m)
    (hr : m ≤ Q) (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (hA : 200 ≤ (d:ℝ)/Q) (ht : scaleD d Q / Q ≤ 1/1000)
    {h : ℝ} (hh : 4 ≤ h) (hcut : (d:ℝ)/Q+h ≤ (d:ℝ)/4)
    (hwin : h*exp (4*h/3) ≤ (d:ℝ)/Q+h) (hsize : (d:ℝ) ≤ m*((d:ℝ)/Q+h))
    (hroom : ((Q:ℝ)-m)/Q ≤ 81/100*fractionOf B) :
    (∏ z ∈ Y, tiltedHit (labelMass G d τ c z) (flexMass G d τ c F z) d (R z)) ≤
      (p d Q)^Y.card * exp (-(17/100)*scaleD d Q*Y.card*fractionOf B -
        strength d Q h*Y.card*fractionOf F + scaleD d Q*cutError d Y B +
        strength d Q h*cutError d Y F) := by
  have hd' : 0 < d := by omega
  refine rows_product Y R (labelMass G d τ c) (flexMass G d τ c F)
    (fun z _ => flex_nonneg G d τ c F z) (fun z _ => flex_le G d τ c F z)
    (fun z _ => label_sum G d τ c hd' reg z) hm hr hQ hd hA ht hh hcut hwin hsize
    (by unfold fractionOf; positivity) hroom ?_ ?_
  · refine (arcs_lower G d hd' reg spec Y B).trans_eq ?_
    rw [← sum_target G d τ Y hY B]
    exact sum_congr rfl fun z hz => (outside_sum G d τ c hd' reg z (R z) B (ok z hz)).symm
  · refine (arcs_lower G d hd' reg spec Y F).trans_eq ?_
    rw [← sum_target G d τ Y hY F]
    exact sum_congr rfl fun z hz => (inside_sum G d τ c F z (R z) B hf (ok z hz)).symm

end PaperB.Penalty87
#print axioms PaperB.Penalty87.graph_product
#print axioms PaperB.Penalty87.outside_sum
#print axioms PaperB.Penalty87.inside_sum
