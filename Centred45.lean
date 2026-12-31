module
public import Spectral45

@[expose] public section

/-! One centred adjacency estimate implies both positive-vector estimates.
The two consequences can then be restricted to a subgraph independently. -/
noncomputable section
open Real Finset PaperB
open scoped Classical

namespace Centred45
variable {V : Type*} [Fintype V]

def residual (G : Network V) (d : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ x, ((∑ y ∈ G.nb x, f y) - d / (Fintype.card V : ℝ) * (∑ y, f y))^2 ≤
    100 * d * ∑ x, (f x)^2

private lemma total (G : Network V) (d : ℝ) (reg : ∀ x, ((G.nb x).card : ℝ) = d)
    (f : V → ℝ) : (∑ x, ∑ y ∈ G.nb x, f y) = d * ∑ y, f y := by
  calc
    _ = ∑ x, ∑ y, if y ∈ G.nb x then f y else 0 := by
      simp only [Fintype.sum_ite_mem]
    _ = ∑ y, ∑ x, if x ∈ G.nb y then f y else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      simp only [G.sym x y]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_ite_mem (G.nb y) (fun _ => f y), sum_const, nsmul_eq_mul, reg y]

private lemma decompose (G : Network V) (d : ℝ) (reg : ∀ x, ((G.nb x).card : ℝ) = d)
    (f : V → ℝ) :
    (∑ x, (∑ y ∈ G.nb x, f y)^2) =
      (∑ x, ((∑ y ∈ G.nb x, f y) - d / (Fintype.card V : ℝ) * ∑ y, f y)^2) +
      d^2 / (Fintype.card V : ℝ) * (∑ y, f y)^2 := by
  let c := d / (Fintype.card V : ℝ) * ∑ y, f y
  calc
    _ = ∑ x, (((∑ y ∈ G.nb x, f y) - c)^2 + 2*c*(∑ y ∈ G.nb x, f y) - c^2) := by
      refine sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, total G d reg, sum_const,
          card_univ, nsmul_eq_mul, add_sub_assoc]
      congr 1
      unfold c
      by_cases hn : (Fintype.card V : ℝ) = 0
      · simp [hn]
      field_simp
      ring

theorem both (G : Network V) (d : ℝ) (hd : 0 ≤ d)
    (reg : ∀ x, ((G.nb x).card : ℝ) = d) (h : residual G d) :
    Spectral45.bilinear G d ∧ Spectral45.expansion G d := by
  constructor
  · intro f g _ _
    let c := d / (Fintype.card V : ℝ) * (∑ y, f y)
    let r := fun x => (∑ y ∈ G.nb x, f y) - c
    have hbase : (∑ x, r x ^ 2) ≤ 100 * d * ∑ x, (f x)^2 := h f
    have hf : 0 ≤ ∑ x, (f x)^2 := sum_nonneg fun x _ => sq_nonneg _
    have hg : 0 ≤ ∑ x, (g x)^2 := sum_nonneg fun x _ => sq_nonneg _
    have hcs : (∑ x, g x * r x) ≤
        10 * Real.sqrt d * Real.sqrt (∑ x, (f x)^2) * Real.sqrt (∑ x, (g x)^2) := by
      apply le_of_sq_le_sq _ (by positivity)
      calc
        _ ≤ (∑ x, (g x)^2) * ∑ x, (r x)^2 := sum_mul_sq_le_sq_mul_sq univ g r
        _ ≤ (∑ x, (g x)^2) * (100 * d * ∑ x, (f x)^2) :=
          mul_le_mul_of_nonneg_left hbase hg
        _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt hf, Real.sq_sqrt hg]
          ring
    calc
      _ = (∑ x, g x * r x) + c * (∑ x, g x) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        unfold r
        ring
      _ ≤ _ := add_le_add_left hcs _
  · intro f _
    rw [decompose G d reg f]
    exact add_le_add_left (h f) _

end Centred45

#print axioms Centred45.both
