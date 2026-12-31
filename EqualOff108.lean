module
public import EqualUnion108
public import Locate108

@[expose] public section

/-! The off-diagonal mass suffices to bound the sum of the coupon costs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {t : Cell q → ℝ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ}

theorem offRow_eq (t : Cell q → ℝ) (j : Fin q) :
    offRow t j = ∑ k ∈ univ.erase j, t (j,k) := by
  rw [sum_erase_eq_sub (mem_univ _)]
  rfl

theorem offRow_sum (ht : Law t) :
    ∑ j, offRow t j = 1 - ∑ j, t (j,j) := by
  unfold offRow
  rw [sum_sub_distrib,(lineRow_law ht).total]

theorem offRow_mass (B : Balanced x) :
    ∑ j, offRow (cell x) j ≤ defects x / q := by
  have hp : 0 < (q:ℝ) := by linarith only [size B]
  have hb : ∑ j ∈ (J x)ᶜ, (1-R x j j) ≤ ((J x)ᶜ.card:ℝ) := by
    have h := sum_le_sum (s:=(J x)ᶜ) (f:=fun j => 1-R x j j) (g:=fun _ => (1:ℝ))
      fun i _ => sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (B.nn i i))
    simpa using h
  rw [offRow_sum (cell_law B),le_div_iff₀ hp]
  have h : ∑ j, (1-R x j j) ≤ defects x := by
    rw [←sum_compl_add_sum (J x)]
    exact add_le_add hb le_rfl
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,
    R,←mul_sum] at h
  unfold cell
  linarith only [h]

theorem offRow_transfer (B : Balanced x) (hq : (200:ℝ) ≤ q) (a : Cell q)
    (ht : Law t) :
    ∑ j, offRow t j ≤ 4*(defects x/q) + 2*hell t (ref x a) := by
  have hw := ref_law B a
  have h (j k : Fin q) : t (j,k) ≤
      4*cell x (j,k)+2*(√(t (j,k))-√(ref x a (j,k)))^2 := by
    linarith only [sq_sqrt (ht.nn (j,k)),sq_sqrt (hw.nn (j,k)),
      sq_nonneg (√(t (j,k))-2*√(ref x a (j,k))),
      ref_upper B hq a (j,k),(cell_law B).nn (j,k)]
  have h' (j : Fin q) : offRow t j ≤ 4*offRow (cell x) j +
      2*∑ k, (√(t (j,k))-√(ref x a (j,k)))^2 := by
    have he := sum_le_sum (s:=univ.erase j) fun k _ => h j k
    rw [sum_add_distrib,←mul_sum,←mul_sum,←offRow_eq,←offRow_eq] at he
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by norm_num)))
  have he := sum_le_sum (s:=univ) fun j _ => h' j
  rw [sum_add_distrib,←mul_sum,←mul_sum] at he
  unfold hell
  rw [Fintype.sum_prod_type]
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (offRow_mass B) (by norm_num)) le_rfl)

theorem Profile.coupon_bound (D : Profile x P) (hq : (200:ℝ) ≤ q) {a : Cell q}
    (ha : 0 < cell x a) (i : Fin q) :
    couponSum d (tilted x P a) i ≤ (d:ℝ)*(4*(defects x/q)+3*hsrc x P a) := by
  have hv := freq_law (D.law a ha) D.len
  have ht := tilt_law hv (D.positive_ref ha)
  have h := offRow_transfer D.bal hq a ht
  have h' := tilt_hell_sharp hv (ref_law D.bal a) (D.positive_ref ha)
  have hu : ∑ j, offRow (tilted x P a) j ≤ 4*(defects x/q)+3*hsrc x P a := by
    unfold tilted hsrc
    linarith only [h,h']
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.erase i))
    (f:=coupon d (tilted x P a)) (fun j _ _ => coupon_nonneg ht d j)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  unfold coupon
  linarith only [add_one_le_exp (-(d:ℝ)*offRow (tilted x P a) j)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.offRow_mass
#print axioms PaperB.Overlap107.offRow_transfer
#print axioms PaperB.Overlap107.Profile.coupon_bound
