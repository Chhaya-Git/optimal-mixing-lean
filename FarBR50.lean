module
public import SumBR50

@[expose] public section

/-! The tail beyond the common ratio k is bounded directly by absolute row sums. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50
namespace FarBR50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {i j : ℤ}

open NearBR50

omit [Fintype V] in
lemma row (G : Network V) (r : ℝ) (hk : 1 ≤ k) (hy : ∀ x, 0 ≤ y x)
    (u : V → ℝ) (x w : V) :
    charge G r y u x w - near G r k y u x w ≤
      |matrix G r x w| * y x * (2/k*(y w*u w^2)) := by
  have hx := hy x
  have hw := hy w
  unfold near
  split
  · rw [sub_self]
    positivity
  rename_i h
  have hp : 0 < (k:ℝ) := by positivity
  have he : |u x| ≤ 2/(k:ℝ)*|u w| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    have hh : |u x| ≤ 2*scale (BandsBR50.row u x) := high (u x)
    linarith only [h,mul_le_mul_of_nonneg_right hh hp.le]
  rw [sub_zero,charge]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg (ActivateBR50.range _ _).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (ActivateBR50.range _ _).2).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hw]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hx) (abs_nonneg _))
    (by positivity : 0 ≤ y w*|u w|)) ?_
  linarith only [congrArg (fun t => |matrix G r x w| * y x*(2/k)*y w*t) (sq_abs (u w))]

theorem bound (H : CodeBP50.event d ℓ G) (hd : 4 ≤ d)
    (hk : 1 ≤ k) (hl : 0 ≤ ℓ) (hy : ∀ x, 0 ≤ y x) (hu : ∀ x, y x ≤ 1)
    (hD : RowBQ50.budget G y D) (he : ℓ ≤ D) (u : V → ℝ) :
    (∑ x, ∑ w, charge G (d/(Fintype.card V:ℝ)) y u x w) -
      (∑ x, ∑ w, near G (d/(Fintype.card V:ℝ)) k y u x w) ≤
        20002*(D/k)*total y u := by
  let r := d/(Fintype.card V:ℝ)
  simp only [← sum_sub_distrib]
  refine (sum_le_sum fun x _ => sum_le_sum fun w _ => row G r hk hy u x w).trans ?_
  rw [sum_comm,total,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← sum_mul]
  rcases (hy w).eq_or_lt with hw|hw
  · simp [← hw]
  refine (mul_le_mul_of_nonneg_right (RowBQ50.absolute H hd hl hy hu hD he w hw)
    (show 0 ≤ 2/(k:ℝ)*(y w*u w^2) by positivity)).trans_eq ?_
  ring

end FarBR50
#print axioms FarBR50.bound
