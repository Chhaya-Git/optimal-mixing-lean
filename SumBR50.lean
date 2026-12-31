module
public import NearBR50

@[expose] public section

/-! Sum the level tests and use symmetry to recover the full quadratic form. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50
namespace SumBR50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {i j : ℤ}

open NearBR50

lemma triangle (G : Network V) (r : ℝ) (y u : V → ℝ) :
    2*(∑ x, ∑ w, charge G r y u x w) =
      - form G r (fun x => y x*u x) (fun x => y x*u x) := by
  let f := charge G r y u
  have he : ∑ x, ∑ w, f x w = ∑ x, ∑ w, f w x := sum_comm
  rw [two_mul]
  change (∑ x, ∑ w, f x w)+(∑ x, ∑ w, f x w) = _
  conv => lhs; rhs; rw [he]
  rw [← sum_add_distrib,form,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun w _ => ?_
  unfold f charge
  rw [RowBQ50.symmetric G r w x]
  linarith only [congrArg (fun t => t*(matrix G r x w*(y x*u x)*(y w*u w)))
    (ActivateBR50.flip (row u x) (row u w))]

theorem bound (H : CodeBP50.test d k ℓ G)
    (hk : 1 ≤ k) (hl : 0 ≤ ℓ) (hy : ∀ x, 0 ≤ y x) (hu : ∀ x, y x ≤ 1)
    (hD : (d/(Fintype.card V:ℝ))*(∑ x, y x) ≤ 10000*D) (u : V → ℝ) :
    ∑ x, ∑ w, near G (d/(Fintype.card V:ℝ)) k y u x w ≤
      (4096*k*ℓ + 40000*(D/k))*total y u := by
  let r := d/(Fintype.card V:ℝ)
  have he (i : ℤ) :
      ∑ x with row u x=i, ∑ w, near G r k y u x w ≤
        2048*k*ℓ*(scale i^2*R y u i) + 4*(r/k)*P y u i*total y u := by
    refine scalar G y u i k hy (by unfold r; positivity) hl ?_
    exact RealBQ50.weighted hl hk H
      (fun x => (left_cap hy i u x).trans (hu x))
      (fun x => (right_range hy i u x).1) (fun x => (right_range hy i u x).2.trans (hu x))
      (fun x => (right_test i k u x).1) (fun x => (right_test i k u x).2)
  have hs := sum_le_sum (s:=levels u) (fun i _ => he i)
  rw [sum_fiberwise_of_maps_to (fun x hx => show row u x ∈ levels u from mem_image_of_mem _ hx),
    sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,level_total] at hs
  have hr : r*(∑ x, y x) ≤ 10000*D := hD
  have hv : 0 ≤ total y u := sum_nonneg fun _ _ => mul_nonneg (hy _) (sq_nonneg _)
  refine hs.trans ?_
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left (tail_total hy u)
      (by positivity : 0 ≤ (k:ℝ)*ℓ),
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (k:ℝ)⁻¹*total y u)]

end SumBR50
#print axioms SumBR50.bound
