module
public import RowBQ50

@[expose] public section

/-! Dyadic levels with strictly positive scale, including for zero coordinates. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50
namespace BandsBR50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {i j : ℤ}

def scale (i : ℤ) := (2:ℝ)^i

lemma pos (i : ℤ) : 0 < scale i := by unfold scale; positivity

lemma monotone : Monotone scale := fun _ _ h =>
  (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mpr h

lemma double (i : ℤ) : scale (i+1) = 2*scale i := by
  unfold scale
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]

def index (t : ℝ) : ℤ :=
  if ht : t = 0 then 0 else
    Classical.choose (exists_mem_Ico_zpow (abs_pos.mpr ht) (by norm_num : (1:ℝ)<2))

lemma low {t : ℝ} (h : t ≠ 0) : scale (index t) ≤ |t| := by
  rw [index,dite_eq_right h]
  exact (Classical.choose_spec (exists_mem_Ico_zpow (abs_pos.mpr h)
    (by norm_num : (1:ℝ)<2))).1

lemma high (t : ℝ) : |t| ≤ 2*scale (index t) := by
  by_cases h : t = 0
  · rw [h,abs_zero]
    exact mul_nonneg (by norm_num) (pos _).le
  rw [← double,index,dite_eq_right h]
  exact (Classical.choose_spec (exists_mem_Ico_zpow (abs_pos.mpr h)
    (by norm_num : (1:ℝ)<2))).2.le

lemma geometric (S : Finset ℤ) {t : ℝ} (h : ∀ i ∈ S, scale i ≤ t) :
    ∑ i ∈ S, scale i^2 ≤ 2*t^2 := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]; positivity
    let i := S.max' he
    have hi : i ∈ S := max'_mem S he
    have hs : ∀ j ∈ S.erase i, scale j ≤ scale i/2 := by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have ht : j < i := lt_of_le_of_ne (le_max' S j hj) hne
      have hu := monotone (by omega : j+1 ≤ i)
      rw [double] at hu
      linarith
    have hh := ih _ (erase_ssubset hi) hs
    rw [← add_sum_erase _ _ hi]
    linarith only [hh,pow_le_pow_left₀ (pos i).le (h i hi) 2,sq_nonneg (scale i)]

def row (u : V → ℝ) (x : V) := index (u x)
def levels (u : V → ℝ) := univ.image (row u)

def total (y u : V → ℝ) := ∑ x, y x*u x^2

def R (y u : V → ℝ) (i : ℤ) := ∑ x, if scale i ≤ |u x| then y x else 0
def P (y u : V → ℝ) (i : ℤ) := ∑ x with row u x=i, y x

lemma level_total (y u : V → ℝ) : ∑ i ∈ levels u, P y u i = ∑ x, y x :=
  sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem (row u) hx) y

theorem tail_total (hy : ∀ x, 0 ≤ y x) (u : V → ℝ) :
    ∑ i ∈ levels u, scale i^2*R y u i ≤ 2*total y u := by
  unfold R total
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  refine (mul_le_mul_of_nonneg_right (geometric _ (t:=|u x|)
    (fun _ h => (mem_filter.mp h).2)) (hy x)).trans_eq ?_
  rw [sq_abs];ring

end BandsBR50
#print axioms BandsBR50.tail_total
