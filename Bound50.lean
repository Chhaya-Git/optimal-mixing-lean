module
public import Error50

@[expose] public section

/-! An absolute lower bound on κ suffices. This estimate holds for
every function, without imposing a bound on its second moment. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49
open Exponential50 Frame45 Square50
namespace Bound50
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {u ℓ K κ α : ℝ} {w : V → V → ℝ}

lemma log_bound (H : Frame G L ℓ K) : fee (Fintype.card C) + 5 ≤ 4 * ℓ := by
  unfold fee
  have hp := H.pos
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  have hk := H.hK
  have hpK : 0 < K := by linarith
  have hB : 1 ≤ 3 * B := by
    unfold B; linarith [Real.add_one_le_exp 400]
  have hK : K ≤ ℓ := by
    have h : K ≤ 3*B*K := le_mul_of_one_le_left hpK.le hB
    linarith only [H.size, hk, pow_le_pow_left₀ hpK.le h 2, le_self_pow₀ hk (by decide : 2 ≠ 0)]
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [H.min] : (2:ℝ) ≤ ℓ)
  have hq : 0 < (Fintype.card C:ℝ) := Nat.cast_pos.mpr H.hq
  have hw := Real.log_le_log (mul_pos hq (exp_pos _)) H.win
  rw [Real.log_mul hq.ne' (exp_pos _).ne', Real.log_exp, Real.log_mul hpK.ne' hp.ne'] at hw
  linarith [H.min,H.threshold, Real.log_le_sub_one_of_pos hpK,
    Real.log_le_sub_one_of_pos hp, Real.log_nonneg h1]


lemma scale (H : Frame G L ℓ K) (hκ : 10000 ≤ κ) :
    let u := κ*ℓ
    let a := fee (Fintype.card C)
    1 ≤ u ∧ 72 * (18*u*a+2) ≤ u^2 ∧ 5 * (9*u*(a+5)) ≤ u^2 := by
  intro u a
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  have h2 : 10000*ℓ ≤ u := mul_le_mul_of_nonneg_right hκ H.pos.le
  have hu : 1 ≤ u := by linarith only [h1,h2]
  have ha : a + 5 ≤ 4*ℓ := log_bound H
  have h3 : 1400 * (a + 5) ≤ u := by linarith only [h2,h1,ha]
  have h4 : 225 * (a + 5) ≤ u := by linarith only [h2,h1,ha]
  have h5 : 0 ≤ a := (Scale49.of_frame H).log_nn
  refine ⟨hu,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ u),
      mul_nonneg (by linarith : 0 ≤ u) h5, hu]
  · linarith only [mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ u),
      mul_nonneg (by linarith : 0 ≤ u) h5,hu]

theorem square (H : Frame G L ℓ K) (hκ : 10000 ≤ κ) (hw : Weights G w)
    (f : LState G L → ℝ) : Moment50.squareBound (κ*ℓ) (1/64) f w := by
  obtain ⟨hu,hd,hs⟩ := scale H hκ
  apply Square50.absorb _ f hw
  have hp : 0 < (κ*ℓ)^2 := pow_pos (by linarith) _
  apply le_of_mul_le_mul_left _ hp
  linarith only [Error50.aggregate H hu hw f,
    mul_le_mul_of_nonneg_right hd (Moment50.deriv_nn (κ*ℓ) f w hw.nn),
    mul_le_mul_of_nonneg_right hs (Moment50.diag_nn (κ*ℓ) f)]

theorem smaller (H : Frame G L ℓ K) (hκ : 10000 ≤ κ) (hw : Weights G w)
    (f : LState G L → ℝ) (ha : α ≤ 1/64) : Moment50.squareBound (κ*ℓ) α f w := by
  have h := square H hκ hw f
  unfold Moment50.squareBound at *
  linarith only [h,mul_le_mul_of_nonneg_right ha (Moment50.deriv_nn (κ*ℓ) f w hw.nn)]

omit [Fintype V] in
lemma one (G : Network V) : Weights G (fun _ _ => 1) :=
  ⟨fun _ _ => zero_le_one, fun _ => rfl, fun _ _ _ => rfl⟩

lemma actual (H : Frame G L ℓ K) (hsub : ∀ x, G.nb x ⊆ A.nb x) :
    Weights G (Feasible49.weight A G (Fintype.card C) ℓ) := by
  refine ⟨Feasible49.nonneg H A, fun x => ?_,fun x y hy => ?_⟩
  · exact ite_eq_left (Feasible49.near A x (mem_insert_self _ _))
  · exact ite_eq_left (Feasible49.near A x (mem_insert_of_mem (hsub x hy)))

end Bound50
#print axioms Bound50.square
#print axioms Bound50.actual
