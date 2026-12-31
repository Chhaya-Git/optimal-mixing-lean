module
public import Target50Replay

@[expose] public section

/-! A linear cut estimate extends to fractional tests by thresholding the coefficients. -/
noncomputable section
open scoped Classical
open Finset Real PaperB
namespace LinearBQ50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r x D A B L z : ℝ}

lemma positive (a : V → ℝ) (L : ℝ) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (h : ∀ X : Finset V, ∑ i ∈ X, a i ≤ L*X.card+B) :
    ∑ i, p i*a i ≤ L*(∑ i, p i)+B := by
  have ht (i : V) : p i*(a i-L) ≤ if L < a i then a i-L else 0 := by
    split
    · exact mul_le_of_le_one_left (by linarith) (hu i)
    exact mul_nonpos_of_nonneg_of_nonpos (hp i) (by linarith)
  have he := sum_le_sum (s:=univ) (fun i _ => ht i)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,← sum_filter,sum_const,nsmul_eq_mul] at he
  linarith only [he,h (univ.filter (fun i => L < a i))]

theorem extend (K : V → V → ℝ) (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 1)
    (h : ∀ X Y : Finset V, ∑ i ∈ X, ∑ j ∈ Y, K i j ≤ L*(X.card+(Y.card:ℝ))) :
    ∑ i, ∑ j, p i*(a j*K i j) ≤ L*((∑ i, p i)+∑ j, a j) := by
  simp only [← mul_sum]
  rw [mul_add]
  refine positive _ _ hp hu ?_
  intro X
  rw [sum_comm]
  simp only [← mul_sum]
  rw [add_comm]
  refine positive _ _ ha hb ?_
  intro Y
  rw [sum_comm,add_comm,← mul_add]
  exact h X Y

end LinearBQ50
#print axioms LinearBQ50.extend
