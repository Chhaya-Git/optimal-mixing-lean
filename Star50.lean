module
public import Tilt50

@[expose] public section

/-! Convert the independent-neighbour entropy cost to the move form
and restore the at most four omitted neighbours. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Rare44
open Redraw48 Exponential50 Load50 Tilt50 Frame45
namespace Star50
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {i : ↥(L x)} {A : Finset V} {u ℓ K : ℝ}

lemma site_nn (u : ℝ) (F : Env G L x i → ℝ) (y : V) : 0 ≤ Derivative49.site u F y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (nn _ _ _) (sq_nonneg _)

lemma compare (hu : 1 ≤ u) (s : Env G L x i) (y : V) :
    1 / ((act (mark G L x i) s y).card:ℝ) ≤ 2*u * rate u y (src s) := by
  have hp : (1:ℝ) ≤ (act (mark G L x i) s y).card :=
    by exact_mod_cast card_pos.mpr ⟨_,mem_act_self _ s y⟩
  have ha := Derivative49.extra s y
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ u by linarith)
  have hh' := mul_le_mul_of_nonneg_right hu (show 0 ≤ ((act (mark G L x i) s y).card:ℝ)
    from Nat.cast_nonneg _)
  rw [rate,← mul_div_assoc,div_le_div_iff₀ (by linarith) ((size (src s) y).trans_le (le_max_right _ _)),
    one_mul,mul_one]
  exact max_le (by linarith) (by linarith)

lemma variance (hu : 1 ≤ u) (F : Env G L x i → ℝ) (y : V) :
    condVar (experiment (mark G L x i) {y} 0) F ≤
      2 * u * Derivative49.site u F y := by
  let L' := mark G L x i
  let X := experiment (G:=G) L' {y} 0
  have hp : 0 ≤ u := by linarith
  rw [condVar,Derivative49.site,mul_sum]
  refine sum_le_sum fun s _ => (Derivative49.var X F s).trans ?_
  rw [mul_sum, choices, sum_filter]
  refine sum_le_sum fun t _ => ?_
  rcases (X.nonneg s t).eq_or_lt with h0|h
  · rw [← h0,zero_mul]
    split_ifs
    · exact mul_nonneg (by positivity) (mul_nonneg (nn _ _ _) (sq_nonneg _))
    · exact le_rfl
  have sup := Telescope49.support (Telescope49.single G y) h
  have ht : atSite y s t := fun v hv => sup.1 v (by simpa using hv)
  rw [ite_eq_left ht, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold X
  rw [Split45.P_form L' _ (Telescope49.single G y),Rare44.ind_pos sup,prod_singleton]
  simp only [eff,skip,Nat.not_lt_zero,ite_false]
  exact compare hu s y

lemma omissions (H : Frame G L ℓ K) (u : ℝ) (s : Env G L x i) (j : C) :
    load u s (G.nb x) j ≤ load u s (Shape45.S G x x x) j + 4 := by
  let p y := if j ∈ act (mark G L x i) s y then rate u y (src s) else 0
  have h (y : V) : p y ≤ 1 := by unfold p; split; exact Rate50.small _ _ _; norm_num
  have hcard := (Shape45.cost_unicyclic G x x x (H.ball x)).2
  unfold load
  rw [← sum_sdiff (Shape45.S_sub G x x x),add_comm]
  refine add_le_add le_rfl ((sum_le_sum fun y _ => h y).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hcard

lemma full (H : Frame G L ℓ K) (hu : 1 ≤ u) (F : Env G L x i → ℝ) (s : Env G L x i) :
    u^2 * demand u F (G.nb x) s ≤ u^2 * demand u F (Shape45.S G x x x) s +
      4 * u * value u F s := by
  have h := sum_le_sum (s:=available s) fun j _ => omissions H u s j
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
  have h := sum_le_sum (s:=univ) fun s _ => full H hu F s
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

end Star50
#print axioms Star50.variance
#print axioms Star50.estimate
