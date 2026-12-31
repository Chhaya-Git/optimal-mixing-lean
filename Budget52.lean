module
public import Field52

@[expose] public section

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49
namespace Lift52
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
open Cells51 Moves49

/-! The two estimates to be proved on the independent-set graphs.
All quantities are unnormalised. The nonuniform charge R can depend on
the background, and is paid with its residual weight. -/
open Moment50 Forms50
variable (f : LState G L → ℝ)

def Flat (V : Type*) := fun (_ _ : V) => (1:ℝ)

def Per (u b a k z : ℝ) (w : V → V → ℝ) (R : C → LState G L → ℝ) :=
  ∀ i t, 0 ≤ av b i t (J f u i) + a * av b i t (E f u b i) +
    k * av b i t (H f u b w i) + z * av b i t (H f u b (Flat V) i) + R i t

def Budget (u c α δ p : ℝ) (w : V → V → ℝ) : Prop :=
  ∃ (b W a k z r : ℝ) (R : C → LState G L → ℝ),
    1 ≤ b ∧ b ≤ u ∧ 2 ≤ W ∧ u ≤ W*b ∧ 0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ z ∧
    a + r + z*W*64*(δ/2+p) ≤ c/2 ∧ k*W ≤ α/2 ∧
    (∑ i, ∑ t, residual i b t * R i t) ≤ r * energy u f ∧ Per f u b a k z w R

lemma unrestricted {δ p u : ℝ}
    (hs : squareBound u (1/64) f (Flat V)) (he : second u f ≤ δ/2 * energy u f)
    (hc : -p * energy u f ≤ conflict u f) :
    Derivative49.form u f (Flat V) ≤ 64*(δ/2+p) * energy u f := by
  unfold squareBound Flat at hs
  rw [full] at hs
  unfold Flat
  linarith only [hs,hc,he,diag_nn u f]

theorem sign {u c α δ p : ℝ} {w : V → V → ℝ} (hn : ∀ x y, 0 ≤ w x y)
    (hs : squareBound u (1/64) f (Flat V)) (he : second u f ≤ δ/2 * energy u f)
    (hc : -p * energy u f ≤ conflict u f) (q : Budget f u c α δ p w) :
    signedBound u c α f w := by
  obtain ⟨b,W,a,k,z,r,R,hb,hu,hw,h,ha,hk,hz,cap,loc,bad,per⟩ := q
  obtain ⟨hJ,hE,hH⟩ := lift f hb hu hw h w hn
  have hA := (lift f hb hu hw h (Flat V) (fun _ _ => zero_le_one)).2.2
  have hU := unrestricted f hs he hc
  have hsum := sum_nonneg (s:=univ) (fun i _ => sum_nonneg (s:=univ) (fun t _ =>
    mul_nonneg (residual_nn (by linarith : 0 < b) i t) (per i t)))
  simp only [mul_add,sum_add_distrib] at hsum
  simp_rw [mul_left_comm (residual _ _ _) a, mul_left_comm (residual _ _ _) k,
    mul_left_comm (residual _ _ _) z, ← mul_sum] at hsum
  rw [hJ] at hsum
  have hpos : 0 ≤ energy u f :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (nn _ _ _) (sq_nonneg _)
  have hA' := hA.trans (mul_le_mul_of_nonneg_left hU (by linarith))
  have ha' := mul_le_mul_of_nonneg_left hE ha
  have hk' := mul_le_mul_of_nonneg_left hH hk
  have hz' := mul_le_mul_of_nonneg_left hA' hz
  unfold signedBound
  linarith only [hsum,bad,ha',hk',hz',mul_le_mul_of_nonneg_right cap hpos,
    mul_le_mul_of_nonneg_right loc (deriv_nn u f w hn)]

end Lift52
