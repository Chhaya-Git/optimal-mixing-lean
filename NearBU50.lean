module
public import ImbalanceBT50
public import Net50Replay

@[expose] public section

/-! Both signs of the simultaneous estimates on pairs of comparable levels. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50 ScopeH50
namespace NearBU50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {σ : ℝ} {i j : ℤ}

open NearBR50

theorem weighted (hl : 0 ≤ ℓ) (hk : 1 ≤ k) (H : CodeBP50.test d k ℓ G)
    (hp : ∀ i, |p i| ≤ 1)
    (hy : ∀ i, 0 ≤ y i) (hy' : ∀ i, y i ≤ 1)
    (hu : ∀ i, |u i| ≤ k) (hu' : ∀ i, u i ≠ 0 → 1 ≤ |u i|) :
    |form G (d/(Fintype.card V:ℝ)) p (fun i => y i*u i)| ≤
      cost ℓ (d/(Fintype.card V:ℝ)) k (mass p) (2*∑ i, y i*u i^2) (mass p+∑ i, y i) := by
  have h₁ := RealBQ50.weighted hl hk H hp hy hy' hu hu'
  have h₂ := RealBQ50.weighted hl hk H (p:=fun i => -p i) (by simpa using hp) hy hy' hu hu'
  simp only [form,mul_neg,neg_mul,sum_neg_distrib,mass,abs_neg] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

lemma scalar (G : Network V) (y u : V → ℝ) (i : ℤ) (k : ℕ)
    (hy : ∀ x, 0 ≤ y x) (hr : 0 ≤ r) (hl : 0 ≤ ℓ)
    (h : |form G r (left i y u) (fun w => active i y u w*right i k u w)| ≤
      cost ℓ r k (mass (left i y u)) (2*∑ w, active i y u w*right i k u w^2)
        (mass (left i y u)+∑ w, active i y u w)) :
    |∑ x with row u x=i, ∑ w, near G r k y u x w| ≤
      2048*k*ℓ*(scale i^2*R y u i) + 4*(r/k)*P y u i*total y u := by
  rw [identity,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*scale i^2)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*scale i^2)).trans ?_
  rw [cost,mul_add]
  refine add_le_add ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left (small hy i u)
      (by positivity : 0 ≤ (k:ℝ)*ℓ*scale i^2)]
  have hp := pos i
  have hv : 0 ≤ total y u := sum_nonneg fun w _ => mul_nonneg (hy w) (sq_nonneg _)
  have hm : 0 ≤ mass (left i y u) := sum_nonneg fun _ _ => abs_nonneg _
  have he := mul_le_mul_of_nonneg_left (quadratic hy i k u)
    (by positivity : 0 ≤ 4*(r/k)*scale i^2*mass (left i y u))
  have hh : 4*(r/k)*scale i^2*mass (left i y u)*(total y u/scale i^2) =
      4*(r/k)*mass (left i y u)*total y u := by field_simp
  rw [hh] at he
  linarith only [he,mul_le_mul_of_nonneg_left (left_mass hy i u)
    (by positivity : 0 ≤ 4*(r/k)*total y u)]

theorem bound (H : CodeBP50.test d k ℓ G)
    (hk : 1 ≤ k) (hl : 0 ≤ ℓ) (hy : ∀ x, 0 ≤ y x) (hu : ∀ x, y x ≤ 1)
    (hD : (d/(Fintype.card V:ℝ))*(∑ x, y x) ≤ 10000*D) (u : V → ℝ) :
    |∑ x, ∑ w, near G (d/(Fintype.card V:ℝ)) k y u x w| ≤
      (4096*k*ℓ + 40000*(D/k))*total y u := by
  let r := d/(Fintype.card V:ℝ)
  have he (i : ℤ) :
      |∑ x with row u x=i, ∑ w, near G r k y u x w| ≤
        2048*k*ℓ*(scale i^2*R y u i) + 4*(r/k)*P y u i*total y u := by
    refine NearBU50.scalar G y u i k hy (by unfold r; positivity) hl ?_
    exact NearBU50.weighted hl hk H
      (fun x => (left_cap hy i u x).trans (hu x))
      (fun x => (right_range hy i u x).1) (fun x => (right_range hy i u x).2.trans (hu x))
      (fun x => (right_test i k u x).1) (fun x => (right_test i k u x).2)
  have hs := sum_le_sum (s:=levels u) (fun i _ => he i)
  have hs := (abs_sum_le_sum_abs _ _).trans hs
  rw [sum_fiberwise_of_maps_to (fun x hx => show row u x ∈ levels u from mem_image_of_mem _ hx),
    sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,level_total] at hs
  have hr : r*(∑ x, y x) ≤ 10000*D := hD
  have hv : 0 ≤ total y u := sum_nonneg fun _ _ => mul_nonneg (hy _) (sq_nonneg _)
  refine hs.trans ?_
  simp only [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left (tail_total hy u)
      (by positivity : 0 ≤ (k:ℝ)*ℓ),
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (k:ℝ)⁻¹*total y u)]


end NearBU50
#print axioms NearBU50.bound
