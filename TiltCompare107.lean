module
public import Tilt107

@[expose] public section

/-! Squared Hellinger distance for the tilted law and a count of the cells
on which the tilted and reference laws differ at a given scale. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {A : Type*} [Fintype A] {v w : A → ℝ}

/-- A geometric mean lies between its two nonnegative arguments. -/
private theorem between_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√(a*b)-b)^2 ≤ (a-b)^2 := by
  rcases le_total a b with h|h
  · have h₁ : a ≤ √(a*b) := by
      simpa only [Real.sqrt_mul_self ha] using
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)
    have h₂ : √(a*b) ≤ b := by
      simpa only [Real.sqrt_mul_self hb] using
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hb)
    rw [← neg_sq (√(a*b)-b),← neg_sq (a-b),neg_sub,neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h₂) (sub_le_sub_left h₁ _) 2
  · have h₁ : b ≤ √(a*b) := by
      simpa only [Real.sqrt_mul_self hb] using
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hb)
    have h₂ : √(a*b) ≤ a := by
      simpa only [Real.sqrt_mul_self ha] using
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h ha)
    exact pow_le_pow_left₀ (sub_nonneg.mpr h₁) (sub_le_sub_right h₂ _) 2

theorem hell_nonneg (v w : A → ℝ) : 0 ≤ hell v w :=
  sum_nonneg fun _ _ => sq_nonneg _

private theorem square_price {Q a b : ℝ} (hQ : 0 ≤ Q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : Q*a ≤ 2) (hb' : Q*b ≤ 2) :
    (Q*a-Q*b)^2 ≤ 8*Q*(√a-√b)^2 := by
  have h : Q*(√a+√b)^2 ≤ 8 := by
    have h₀ : (√a+√b)^2 ≤ 2*(a+b) := by
      linarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,sq_nonneg (√a-√b)]
    linarith only [mul_le_mul_of_nonneg_left h₀ hQ,ha',hb']
  have e : Q*a-Q*b = Q*(√a+√b)*(√a-√b) := by
    rw [mul_assoc,← sq_sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hb,mul_sub]
  rw [e]
  calc
    _ = (Q*(√a+√b)^2) * (Q*(√a-√b)^2) := by ring
    _ ≤ 8 * (Q*(√a-√b)^2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

/-- A deterministic count for any two laws on a given set of bounded cells. -/
theorem hell_count (hv : Law v) (hw : Law w) (D : Finset A) {Q ε : ℝ}
    (hQ : 0 ≤ Q) (hε : 0 < ε)
    (hv' : ∀ a ∈ D, Q*v a ≤ 2) (hw' : ∀ a ∈ D, Q*w a ≤ 2) :
    ((D.filter fun a => ε < |Q*v a - Q*w a|).card:ℝ) ≤ 8*Q*hell v w/ε^2 := by
  let E := D.filter fun a => ε < |Q*v a - Q*w a|
  have hb (a : A) (ha : a ∈ E) : ε^2 ≤ 8*Q*(√(v a)-√(w a))^2 := by
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    have hs := pow_le_pow_left₀ hε.le h.le 2
    rw [sq_abs] at hs
    exact hs.trans (square_price hQ (hv.nn a) (hw.nn a) (hv' a ha) (hw' a ha))
  have h := sum_le_sum (s:=E) hb
  rw [sum_const,nsmul_eq_mul,←mul_sum] at h
  rw [le_div_iff₀ (by positivity)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ E) fun _ _ _ => sq_nonneg _

variable (hv : Law v) (hw : Law w) (hs : ∀ a, 0 < v a → 0 < w a)
include hv hw hs

/-- The unnormalised square root is between the two original square roots.
Normalising can only increase its scalar product with the reference. -/
theorem tilt_hell_sharp : hell (tilt v w) w ≤ 3/2 * hell v w := by
  have hZ := affinity_pos hv hs
  have hZ' : affinity v w ≤ 1 := by
    linarith only [affinity_eq hv hw,hell_nonneg v w]
  have ht := tilt_law hv hs
  have hp (a : A) : (√(tilt v w a)-√(w a))^2 ≤
      (√(v a)-√(w a))^2 + tilt v w a - √(v a)*√(w a) := by
    have h₁ : √(√(v a)*√(w a)) ≤ √(tilt v w a) :=
      Real.sqrt_le_sqrt ((le_div_iff₀ hZ).mpr (mul_le_of_le_one_right (by positivity) hZ'))
    have h₂ := between_sq (Real.sqrt_nonneg (v a)) (Real.sqrt_nonneg (w a))
    have h₃ := Real.sq_sqrt (show 0 ≤ √(v a)*√(w a) by positivity)
    have h₄ := Real.sq_sqrt (ht.nn a)
    linarith only [h₂,h₃,h₄,mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg (w a))]
  have h := sum_le_sum (s:=univ) fun a _ => hp a
  rw [sum_sub_distrib,sum_add_distrib,ht.total] at h
  change hell (tilt v w) w ≤ hell v w + 1 - affinity v w at h
  linarith only [h,affinity_eq hv hw]

theorem tilt_hell : hell (tilt v w) w ≤ 4 * hell v w := by
  linarith only [tilt_hell_sharp hv hw hs,hell_nonneg v w]

theorem tilt_count (D : Finset A) {Q ε : ℝ} (hQ : 0 ≤ Q) (hε : 0 < ε)
    (ht : ∀ a ∈ D, Q*tilt v w a ≤ 2) (hw' : ∀ a ∈ D, Q*w a ≤ 2) :
    ((D.filter fun a => ε < |Q*tilt v w a - Q*w a|).card:ℝ) ≤ 12*Q*hell v w/ε^2 := by
  refine (hell_count (tilt_law hv hs) hw D hQ hε ht hw').trans
    (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  linarith only [mul_le_mul_of_nonneg_left (tilt_hell_sharp hv hw hs) hQ]

theorem tilt_count_near (D : Finset A) (u : A → ℝ) {Q ε : ℝ} (hQ : 0 ≤ Q) (hε : 0 < ε)
    (ht : ∀ a ∈ D, Q*tilt v w a ≤ 2) (hw' : ∀ a ∈ D, Q*w a ≤ 2)
    (hu : ∀ a ∈ D, |Q*w a - u a| ≤ ε/2) :
    ((D.filter fun a => ε < |Q*tilt v w a - u a|).card:ℝ) ≤ 48*Q*hell v w/ε^2 := by
  have hsub : (D.filter fun a => ε < |Q*tilt v w a-u a|) ⊆
      (D.filter fun a => ε/2 < |Q*tilt v w a-Q*w a|) := by
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,?_⟩
    linarith only [h,hu a ha,abs_sub_le (Q*tilt v w a) (Q*w a) (u a)]
  refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ?_
  refine (tilt_count hv hw hs D hQ (half_pos hε) ht hw').trans_eq ?_
  field_simp
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tilt_hell_sharp
#print axioms PaperB.Overlap107.tilt_hell
#print axioms PaperB.Overlap107.hell_count
#print axioms PaperB.Overlap107.tilt_count
#print axioms PaperB.Overlap107.tilt_count_near
