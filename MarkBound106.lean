module
public import Reciprocal105

@[expose] public section

/-! Marked derivative bounds for high palettes. The only upper bound
used on q is the elementary q ≤ 2d. Adapted from GrowMarkBound101v103. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Rare44
open Redraw48 Exponential50 Load50 Tilt50 High105
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {i : ↥(L x)} {u ℓ K κ α : ℝ} {w : V → V → ℝ}

namespace HighMoves106
omit [Fintype V] in

/-- The one additional prohibited colour is included in the frame bound. -/
lemma frame (H : Frame G L ℓ K)
    (hb : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2) (x : V) (i : ↥(L x)) :
    Frame G (mark G L x i) ℓ K := by
  refine { H with bans := ?_ }
  intro y
  refine le_trans ?_ (hb y)
  have sub : univ \ mark G L x i y ⊆ insert i.val (univ \ L y) := by
    intro a ha
    simp only [mem_sdiff, mem_univ, true_and, mark] at ha ⊢
    by_cases e : a = i.val
    · exact mem_insert.mpr (.inl e)
    · refine mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mem_univ _, fun h => ha ?_⟩))
      split_ifs
      · exact mem_erase.mpr ⟨e,h⟩
      · exact h
  exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)

end HighMoves106

namespace HighStar106
open Star50

lemma omissions (H : Frame G L ℓ K) (u : ℝ) (s : Env G L x i) (j : C) :
    load u s (G.nb x) j ≤ load u s (Shape45.S G x x x) j + 4 := by
  let p y := if j ∈ act (mark G L x i) s y then rate u y (src s) else 0
  have h (y : V) : p y ≤ 1 := by unfold p; split; exact Rate50.small _ _ _; norm_num
  have hcard := (BandSimple103.cost G x x x H.ball.1)
  unfold load
  rw [← sum_sdiff (Shape45.S_sub G x x x),add_comm]
  refine add_le_add le_rfl ((sum_le_sum fun y _ => h y).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hcard

lemma full (H : Frame G L ℓ K) (hu : 1 ≤ u) (F : Env G L x i → ℝ) (s : Env G L x i) :
    u^2 * demand u F (G.nb x) s ≤ u^2 * demand u F (Shape45.S G x x x) s +
      4 * u * value u F s := by
  have h := sum_le_sum (s:=available s) fun j _ => HighStar106.omissions H u s j
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ u^2 * (rate u x (src s))^2 * F s^2 by positivity)
  have h2 := mul_le_of_le_one_right (mul_nonneg (show 0 ≤ u by linarith) (vnn u F s)) (one hu s)
  unfold value at *
  unfold demand
  linarith only [h1,h2]

theorem estimate (H : Frame G L ℓ K) (hu : 1 ≤ u) (F : Env G L x i → ℝ) :
    u^2 * (∑ s, demand u F (G.nb x) s) ≤
      2 * u * fee (Fintype.card C) * (∑ y ∈ G.nb x, Derivative49.site u F y) +
      u * (fee (Fintype.card C) + 5) * ∑ s, value u F s := by
  let A := Shape45.S G x x x
  have hi := Shape45.S_indep G x x x
  have hs := Shape45.S_sub G x x x
  have h := sum_le_sum (s:=univ) fun s _ => HighStar106.full H hu F s
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  have ht := Tilt50.estimate hu H.hq F hi hs
  have he := Local48.independent (mark G L x i) 0 F A hi
  have hf : 0 ≤ fee (Fintype.card C) :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast H.hq)) (by norm_num)
  have hv := sum_le_sum (s:=A) fun y _ => variance hu F y
  rw [← mul_sum] at hv
  have hb := hv.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => site_nn _ F _)) (by linarith))
  change _ ≤ fee (Fintype.card C) * _ at he
  linarith only [h,ht,he.trans (mul_le_mul_of_nonneg_left hb hf)]

end HighStar106

namespace HighError106
open Square50 Error50
omit [Fintype V] in
lemma log_nn (H : Frame G L ℓ K) : 0 ≤ fee (Fintype.card C) :=
  add_nonneg (Real.log_nonneg (by exact_mod_cast H.hq)) (by norm_num)

lemma per_mark (H : Frame G L ℓ K) (hu : 1 ≤ u) (hw : Weights G w) (F : Env G L x i → ℝ) :
    u^2 * Descent50.cost u F ≤
      (18*u*fee (Fintype.card C) + 2) * (∑ y ∈ univ.erase x, w x y * Derivative49.site u F y) +
      9*u*(fee (Fintype.card C)+5) * ∑ s, value u F s := by
  have hn := log_nn H
  have h : 0 ≤ 18*u*fee (Fintype.card C) + 2 := by positivity
  linarith only [Descent50.combined hu F, HighStar106.estimate H hu F,
    mul_le_mul_of_nonneg_left (neighbours hw u F) h]

theorem aggregate (H : Frame G L ℓ K) (hu : 1 ≤ u) (hw : Weights G w)
    (f : LState G L → ℝ) :
    u^2 * error u f ≤ (18*u*fee (Fintype.card C) + 2) * Derivative49.form u f w +
      9*u*(fee (Fintype.card C)+5) * Graph49.diagonal u f := by
  rw [Error50.count, values, Derivative49.form]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
    simpa only [mul_sum] using HighError106.per_mark H hu hw (field u f)

end HighError106

namespace HighBound106
open Square50

omit [Fintype V] in
lemma log_bound (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) : fee (Fintype.card C) + 5 ≤ 4 * ℓ := by
  unfold fee
  have hq := Real.log_le_log (Nat.cast_pos.mpr H.hq) htop
  rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at hq
  linarith only [hq,H.min,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

omit [Fintype V] in
lemma scale (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) (hκ : 10000 ≤ κ) :
    let u := κ*ℓ
    let a := fee (Fintype.card C)
    1 ≤ u ∧ 72 * (18*u*a+2) ≤ u^2 ∧ 5 * (9*u*(a+5)) ≤ u^2 := by
  intro u a
  have h1 : 1 ≤ ℓ := by linarith [H.min]
  have h2 : 10000*ℓ ≤ u := mul_le_mul_of_nonneg_right hκ H.pos.le
  have hu : 1 ≤ u := by linarith only [h1,h2]
  have ha : a + 5 ≤ 4*ℓ := log_bound H htop
  have h3 : 1400 * (a + 5) ≤ u := by linarith only [h2,h1,ha]
  have h4 : 225 * (a + 5) ≤ u := by linarith only [h2,h1,ha]
  have h5 : 0 ≤ a := HighError106.log_nn H
  refine ⟨hu,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ u),
      mul_nonneg (by linarith : 0 ≤ u) h5, hu]
  · linarith only [mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ u),
      mul_nonneg (by linarith : 0 ≤ u) h5,hu]

theorem square (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) (hκ : 10000 ≤ κ) (hw : Weights G w)
    (f : LState G L → ℝ) : Moment50.squareBound (κ*ℓ) (1/64) f w := by
  obtain ⟨hu,hd,hs⟩ := HighBound106.scale H htop hκ
  apply Square50.absorb _ f hw
  have hp : 0 < (κ*ℓ)^2 := pow_pos (by linarith) _
  apply le_of_mul_le_mul_left _ hp
  linarith only [HighError106.aggregate H hu hw f,
    mul_le_mul_of_nonneg_right hd (Moment50.deriv_nn (κ*ℓ) f w hw.nn),
    mul_le_mul_of_nonneg_right hs (Moment50.diag_nn (κ*ℓ) f)]

theorem smaller (H : Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) (hκ : 10000 ≤ κ) (hw : Weights G w)
    (f : LState G L → ℝ) (ha : α ≤ 1/64) : Moment50.squareBound (κ*ℓ) α f w := by
  have h := square H htop hκ hw f
  unfold Moment50.squareBound at *
  linarith only [h,mul_le_mul_of_nonneg_right ha (Moment50.deriv_nn (κ*ℓ) f w hw.nn)]

end HighBound106

namespace HighCoarse106
open Moment50

theorem full (H : High105.Frame G L ℓ K) (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ) (hκ : 10000 ≤ κ) (f : LState G L → ℝ) :
    Derivative49.form (κ*ℓ) f (fun _ _ => 1) ≤
      64 * (Forms50.second (κ*ℓ) f + exp ℓ * energy (κ*ℓ) f) := by
  have h := HighBound106.square H htop hκ (Bound50.one G) f
  rw [squareBound,Forms50.full] at h
  linarith only [h,Coarse50.lower H.deg (κ*ℓ) f,diag_nn (κ*ℓ) f]

end HighCoarse106

#print axioms HighMoves106.frame
#print axioms HighStar106.estimate
#print axioms HighError106.aggregate
#print axioms HighBound106.square
#print axioms HighBound106.smaller
#print axioms HighCoarse106.full

