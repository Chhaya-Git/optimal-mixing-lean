module
public import Star50

@[expose] public section

/-! If a recolouring at y strictly increases the rate at x, the
new colour at y was available at x. Summing such changes costs
at most the load of the available colours. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Rare44
open Redraw48 Exponential50 Load50 Tilt50 Frame45
namespace Descent50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {i : ↥(L x)} {u : ℝ} {s t : Env G L x i}

def fall (u : ℝ) (s t : Env G L x i) :=
  rate u x (src s) < rate u x (src t)

def base (u : ℝ) (F : Env G L x i → ℝ) (y : V) (s : Env G L x i) :=
  rate u x (src s)^2 * F s ^ 2 * rate u y (src s)

def down (u : ℝ) (F : Env G L x i → ℝ) (y : V) (s t : Env G L x i) :=
  if fall u s t then base u F y s else 0

def changed (u : ℝ) (F : Env G L x i → ℝ) (y : V) (s t : Env G L x i) :=
  if rate u x (src s) = rate u x (src t) then 0 else base u F y s

lemma uses (h : atSite y s t) (hr : fall u s t) : t.1.val y ∈ available s := by
  by_contra he
  have hs : available s ⊆ available t := by
    intro j hj
    rcases mem_insert.mp (Rate50.sub x (Corners49.src_at h) hj) with e|e
    · exact (he (e ▸ hj)).elim
    exact e
  have hp := (size (src s) x).trans_le (le_max_right u _)
  exact not_le.mpr hr (one_div_le_one_div_of_le hp
    (max_le_max le_rfl (Nat.cast_le.mpr (card_le_card hs))))

lemma down_nn (u : ℝ) (F : Env G L x i → ℝ) (y : V) (s t : Env G L x i) :
    0 ≤ down u F y s t := by
  unfold down base
  split_ifs
  · exact mul_nonneg (by positivity) (nn _ _ _)
  exact le_rfl

lemma bound (u : ℝ) (F : Env G L x i → ℝ) (y : V) (s : Env G L x i) :
    ∑ t ∈ choices y s, down u F y s t ≤
      rate u x (src s)^2 * F s^2 * ∑ j ∈ available s,
        if j ∈ act (mark G L x i) s y then rate u y (src s) else 0 := by
  let A := (choices y s).filter (fall u s)
  let B := (available s).filter (fun j => j ∈ act (mark G L x i) s y)
  have h : Set.InjOn (fun t : Env G L x i => t.1.val y) ↑A := by
    intro t ht v hv e
    exact same_colour ((mem_choices _ _ _).mp (mem_filter.mp ht).1)
      ((mem_choices _ _ _).mp (mem_filter.mp hv).1) e
  have sub : A.image (fun t => t.1.val y) ⊆ B := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    obtain ⟨hm,he⟩ := mem_filter.mp ht
    have hh := (mem_choices _ _ _).mp hm
    refine mem_filter.mpr ⟨uses hh he, ?_⟩
    rw [← same hh (G.loopless _)]
    exact mem_act_self _ _ _
  have hc : (A.card:ℝ) ≤ B.card := by
    exact_mod_cast (card_image_of_injOn h).symm.trans_le (card_le_card sub)
  simp only [down,← sum_filter,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (show 0 ≤ base u F y s from
    mul_nonneg (by positivity) (nn _ _ _))).trans_eq (by unfold base; ring)

lemma demand_le (u : ℝ) (F : Env G L x i → ℝ) (s : Env G L x i) :
    ∑ y ∈ G.nb x, ∑ t ∈ choices y s, down u F y s t ≤ demand u F (G.nb x) s := by
  refine (sum_le_sum fun y _ => bound u F y s).trans_eq ?_
  rw [← mul_sum, demand]
  unfold load
  rw [sum_comm]

lemma reverse (hu : 1 ≤ u) (F : Env G L x i → ℝ) (h : atSite y s t) :
    u^2 * changed u F y s t ≤ u^2 * down u F y s t + 8 * u^2 * down u F y t s +
      2 * (rate u y (src s) * (F t - F s)^2) := by
  have hs := down_nn u F y s t
  have ht := down_nn u F y t s
  have hnn := nn u y (src s)
  rcases lt_trichotomy (rate u x (src s)) (rate u x (src t)) with e|e|e
  · have he : changed u F y s t = down u F y s t := by
      rw [changed,down,ite_eq_right e.ne,ite_eq_left (show fall u s t from e)]
    rw [he]
    exact le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  · rw [changed,ite_eq_left e,mul_zero]
    positivity
  · rw [changed,ite_eq_right e.ne.symm]
    have ht' : down u F y t s = base u F y t := ite_eq_left e
    rw [ht']
    have ha := Rate50.twice u x (at_symm (Corners49.src_at h))
    have hb := pow_le_pow_left₀ (nn u x (src s)) ha 2
    have h1 := one hu s
    have he := pow_le_pow_left₀ (mul_nonneg (by linarith) (nn u x (src s))) h1 2
    have hy := Forms50.same_rate u (Corners49.src_at h)
    rw [base,base,hy]
    have h2 := mul_le_mul_of_nonneg_left
      (show F s ^ 2 ≤ 2 * F t ^ 2 + 2 * (F t - F s)^2 by nlinarith [sq_nonneg (2*F t-F s)])
      (show 0 ≤ u^2 * rate u x (src s)^2 * rate u y (src s) by positivity)
    linarith only [h2,mul_nonneg (sq_nonneg u) hs,
      mul_le_mul_of_nonneg_right hb
        (show 0 ≤ u^2 * F t^2 * rate u y (src s) by positivity),
      mul_le_mul_of_nonneg_right he
        (show 0 ≤ rate u y (src s) * (F t - F s)^2 by positivity)]

def cost (u : ℝ) (F : Env G L x i → ℝ) :=
  ∑ y ∈ G.nb x, ∑ s, ∑ t ∈ choices y s, changed u F y s t

theorem combined (hu : 1 ≤ u) (F : Env G L x i → ℝ) :
    u^2 * cost u F ≤ 9 * (u^2 * ∑ s, demand u F (G.nb x) s) +
      2 * ∑ y ∈ G.nb x, Derivative49.site u F y := by
  have h := sum_le_sum (s:=univ) fun s _ => demand_le u F s
  rw [sum_comm] at h
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (sq_nonneg u)) (by norm_num : (0:ℝ) ≤ 9)) le_rfl)
  simp only [cost,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  have hp := sum_le_sum (s:=univ) fun s _ => sum_le_sum (s:=choices y s) fun t ht =>
    reverse hu F ((mem_choices _ _ _).mp ht)
  simp only [sum_add_distrib,← mul_sum,← Rates49.reversal y (down u F y)] at hp
  unfold Derivative49.site
  simp only [← mul_sum]
  linarith only [hp]

end Descent50
#print axioms Descent50.bound
#print axioms Descent50.reverse
#print axioms Descent50.combined
