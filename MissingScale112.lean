module
public import MissingRatio112
public import SingleBridge112
public import DropScale112
public import SmallMain111

@[expose] public section

/-! At the transition scale the single-letter deletion bound is enough
for the Lipschitz estimate for singleton probabilities in (79). -/
noncomputable section
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q D d : ℕ} {I : Finset (Fin q)} {p : Fin q → ℝ} {ℓ r : ℝ}

theorem Scale.lip_price112 (H : Scale D q ℓ r) (hd : d ≤ D) :
    2*d*((K112 q ℓ-1)*K112 q ℓ) ≤ lineFactor111 q ℓ * ((q:ℝ)-1) := by
  have hq := H.qp
  have hl : 0 ≤ ℓ := by linarith only [H.lp]
  have hK : K112 q ℓ ≤ 2 := by
    have ht := mul_le_mul_of_nonneg_right H.tol_bounds.2.1 hq.le
    have hh : 128*ℓ/(q:ℝ) ≤ 1 := by
      rw [div_le_iff₀ hq]
      linarith only [ht,H.tiny112.2,mul_le_mul_of_nonneg_right H.lp hl,sq_nonneg ℓ]
    rw [K112]
    linarith only [hh]
  have hu : (d:ℝ) ≤ ℓ*q := (Nat.cast_le.mpr hd).trans
    (H.eqn.le.trans (mul_le_mul_of_nonneg_right H.high hq.le))
  have hk : K112 q ℓ - 1 = 128*ℓ/(q:ℝ) := by rw [K112,add_sub_cancel_left]
  rw [hk]
  calc
    _ ≤ 2*(ℓ*q)*((128*ℓ/(q:ℝ))*2) := mul_le_mul
      (mul_le_mul_of_nonneg_left hu (by norm_num))
      (mul_le_mul_of_nonneg_left hK (by positivity))
      (mul_nonneg (by positivity) (zero_le_one.trans H.k_ge112)) (by positivity)
    _ = 512*ℓ^2 := by field_simp;ring
    _ ≤ _ := by
      unfold lineFactor111
      rw [div_mul_eq_mul_div,le_div_iff₀ hq]
      linarith only [mul_le_mul_of_nonneg_left H.many (sq_nonneg ℓ),sq_nonneg ℓ]

theorem Scale.singleton_diff_general112 (H : Scale D q ℓ r) (hd : d ≤ D) (hd' : D ≤ d+4)
    (hp : Law p) (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q)
    (i : Fin q) (hi : i ∈ I) (j : Fin q) (hj : j ∈ I) :
    |singletonRatio111 d I p i - singletonRatio111 d I p j| ≤
      lineFactor111 q ℓ * |((q:ℝ)-1)*p i - ((q:ℝ)-1)*p j| := by
  have hdrop : Drop112 d (axis112 p) I ∅ (K112 q ℓ) :=
    H.drop112 (axis_law112 hp) hd hd' (by rw [axis_row112 hp];exact hg) (by simp)
  have hsmall (k) (hk : k ∈ I) : p k ≤ 1/2 :=
    (H.good_mass112 (hg k hk)).trans ((div_le_iff₀ H.qp).mpr (by linarith only [H.many]))
  have hl := singleton_lip112 hp H.k_ge112 (fun _ h => axis_drop112 hp hdrop h)
    (axis_steps112 hp I (Nat.le_succ d)) hi hj (hsmall i hi) (hsmall j hj)
  rw [←mul_sub,abs_mul,abs_of_nonneg (by linarith only [H.many] : 0 ≤ (q:ℝ)-1),←mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_right (H.lip_price112 hd) (abs_nonneg _))

theorem Scale.singleton_diff112 (H : Scale (d+1) q ℓ r)
    (hp : Law p) (hg : ∀ i ∈ I, |((q:ℝ)-1)*p i-1| ≤ tol q)
    (i : Fin q) (hi : i ∈ I) (j : Fin q) (hj : j ∈ I) :
    |singletonRatio111 d I p i - singletonRatio111 d I p j| ≤
      lineFactor111 q ℓ * |((q:ℝ)-1)*p i - ((q:ℝ)-1)*p j| :=
  H.singleton_diff_general112 (Nat.le_succ d) (by omega) hp hg i hi j hj

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.lip_price112
#print axioms PaperB.Overlap107.Scale.singleton_diff_general112
#print axioms PaperB.Overlap107.Scale.singleton_diff112

