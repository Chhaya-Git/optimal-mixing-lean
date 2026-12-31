module
public import Graph50

@[expose] public section
/-! A lower spectral bound for the signed adjacency terms on any induced
subgraph. No low-energy assumption or distribution on states is used. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Pins50

namespace Negative51
variable {V : Type*} [Fintype V] {G : Network V} {d : ℝ}

/-- The constant part of adjacency only increases the quadratic form. -/
theorem signed (hd : 0 ≤ d) (hs : Centred45.residual G d) (f : V → ℝ) :
    -(10 * √d) * ∑ x, f x ^ 2 ≤ ∑ x, ∑ y ∈ G.nb x, f x * f y := by
  let c := d / (Fintype.card V : ℝ) * ∑ y, f y
  let g := fun x => (∑ y ∈ G.nb x, f y) - c
  have h0 : 0 ≤ ∑ x, (f x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hh : -(∑ x, f x * g x) ≤ 10 * √d * ∑ x, f x^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [neg_sq]
    calc
      _ ≤ (∑ x, (f x)^2) * ∑ x, (g x)^2 := sum_mul_sq_le_sq_mul_sq univ f g
      _ ≤ (∑ x, (f x)^2) * (100 * d * ∑ x, f x^2) :=
        mul_le_mul_of_nonneg_left (hs f) h0
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hd]; ring
  have he : (∑ x, ∑ y ∈ G.nb x, f x * f y) = (∑ x, f x * g x) +
      d / (Fintype.card V : ℝ) * (∑ x, f x)^2 := by
    rw [show d / (Fintype.card V : ℝ) * (∑ x, f x)^2 = (∑ x, f x) * c by unfold c; ring,
        sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold g
    rw [← mul_sum]; ring
  rw [he, neg_mul]
  exact le_add_of_le_of_nonneg (neg_le.mp hh) (by positivity)

/-- Use a vector that vanishes on the isolated copies of pinned sites. -/
theorem restricted (hd : 0 ≤ d) (hs : Centred45.residual G d) (U : Finset V) (f : V → ℝ) :
    -(10 * √d) * ∑ x, f x ^ 2 ≤ ∑ x, ∑ y ∈ (free G U).nb x, f x * f y := by
  let g := fun x => if x ∈ U then f x else 0
  have e (x : V) :
      (∑ y ∈ G.nb x, g x * g y) = ∑ y ∈ (free G U).nb x, f x * f y := by
    rw [← Fintype.sum_ite_mem (G.nb x) (fun y => g x * g y),
        ← Fintype.sum_ite_mem ((free G U).nb x) (fun y => f x * f y)]
    refine sum_congr rfl fun y _ => ?_
    simp only [edge]
    by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> simp [g, a, b]
  have h : ∑ x, g x ^ 2 ≤ ∑ x, f x ^ 2 := by
    refine sum_le_sum fun x _ => ?_
    by_cases a : x ∈ U <;> simp [g, a, sq_nonneg]
  have a := signed hd hs g
  simp_rw [e] at a
  exact le_trans (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (by positivity))) a

theorem sum_restricted {Y C : Type*} [Fintype Y] [Fintype C]
    (hd : 0 ≤ d) (hs : Centred45.residual G d) (U : Finset V) (v : Y → C → V → ℝ) :
    -(10 * √d) * (∑ s, ∑ i, ∑ x, v s i x ^ 2) ≤
      ∑ s, ∑ i, ∑ x, ∑ y ∈ (free G U).nb x, v s i x * v s i y := by
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => restricted hd hs U (v s i)
end Negative51
#print axioms Negative51.sum_restricted

