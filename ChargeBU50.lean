module
public import IncomingBU50

@[expose] public section

/-! An edge between distant levels charges its two endpoints at different rates. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50 ScopeH50
namespace ChargeBU50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {σ : ℝ} {i j : ℤ}

open TallBU50 NearBR50 IncomingBU50

lemma young {x w a : ℝ} (ha : 0 < a) :
    2*|x| *|w| ≤ 4/7*a*x^2 + 7/4/a*w^2 := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [sq_nonneg (4*a*|x|-7*|w|),
    congrArg (a^2*·) (sq_abs x),sq_abs w,
    congrArg (·*w^2) (div_mul_cancel₀ ((7:ℝ)/4) ha.ne')]

lemma entry (G : Network V) (u : V → ℝ) (x w : V) (hr : 0 ≤ r) (hd : 0 < d)
    (hk : 0 < k) :
    2*|charge G r (mark u) u x w - near G r k (mark u) u x w| ≤
      (if w ∈ G.nb x ∩ pool u k (BandsBR50.row u x) then 4/7*√(d:ℝ)*u x^2 else 0) +
      (if x ∈ G.nb w then 7/4/√(d:ℝ)*u w^2 else 0) + (4*(r/k)*mark u x)*u w^2 := by
  have hm := (mark_bounds u x).1
  unfold near
  split
  · rw [sub_self,abs_zero,mul_zero]
    split_ifs <;>positivity
  rename_i h
  have hw : w ∈ pool u k (BandsBR50.row u x) := mem_filter.mpr ⟨mem_univ _,lt_of_not_ge h⟩
  rw [sub_zero,charge,abs_mul,abs_neg,mark_entry,mark_entry,abs_of_nonneg (ActivateBR50.range _ _).1]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (abs_nonneg _) (ActivateBR50.range _ _).2) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [abs_mul,abs_mul]
  have hp : 0 < (k:ℝ) := by positivity
  have he : |u x| ≤ 2/(k:ℝ)*|u w| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    have hh : |u x| ≤ 2*scale (BandsBR50.row u x) := high (u x)
    linarith only [h,mul_le_mul_of_nonneg_right hh hp.le]
  have ht : 2*(r*|u x| *|u w|) ≤ (4*(r/k)*mark u x)*u w^2 := by
    by_cases hx : u x=0
    · simp [mark,hx]
    rw [mark,ite_eq_right hx,mul_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hr) (abs_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [← sq_abs (u w)]
    ring
  simp only [mem_inter,hw,and_true,← G.sym x w,matrix]
  split
  · have h₁ : |1-r| ≤ 1+r := by simpa only [abs_one,abs_of_nonneg hr] using abs_sub 1 r
    have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ |u x| *|u w|)
    linarith only [h₂,ht,young (x:=u x) (w:=u w) (sqrt_pos.mpr (Nat.cast_pos.mpr hd))]
  simpa [abs_of_nonneg hr] using ht

end ChargeBU50
#print axioms ChargeBU50.entry
