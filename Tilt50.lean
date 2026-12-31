module
public import Load50

@[expose] public section

/-! Uniform finite-graph estimate for a site's total load. The factor
(u r_x)^2 is at most one and handles changes of the rate during the
redraw without conditioning on a particular list length. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Rare44
open Redraw48 Exponential50 Load50 Flags
namespace Tilt50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {i : ↥(L x)} {A : Finset V} {u : ℝ}

def tilt (u : ℝ) (s : Env G L x i) := (u * rate u x (src s))^2

def Z (u : ℝ) (A : Finset V) (s : Env G L x i) :=
  tilt u s * ∑ j ∈ available s, (load u s A j - fee (Fintype.card C))

def value (u : ℝ) (F : Env G L x i → ℝ) (s : Env G L x i) :=
  ((available s).card : ℝ) * rate u x (src s) * F s ^ 2

def demand (u : ℝ) (F : Env G L x i → ℝ) (A : Finset V) (s : Env G L x i) :=
  rate u x (src s)^2 * F s ^ 2 * ∑ j ∈ available s, load u s A j

lemma one (hu : 1 ≤ u) (s : Env G L x i) : u * rate u x (src s) ≤ 1 := by
  have hp : 0 < u := by linarith
  exact (mul_le_mul_of_nonneg_left (Rate50.upper hp _ _) hp.le).trans_eq (by field_simp)

lemma bounds (hu : 1 ≤ u) (s : Env G L x i) : 0 ≤ tilt u s ∧ tilt u s ≤ 1 := by
  have hp : 0 < u := by linarith
  exact ⟨sq_nonneg _,pow_le_one₀ (mul_nonneg hp.le (nn _ _ _)) (one hu s)⟩

lemma vnn (u : ℝ) (F : Env G L x i → ℝ) (s : Env G L x i) : 0 ≤ value u F s :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (nn _ _ _)) (sq_nonneg _)

lemma base (hu : 1 ≤ u) (F : Env G L x i → ℝ) (s : Env G L x i) :
    F s ^ 2 ≤ u * value u F s := by
  have ha : (1:ℝ) ≤ (available s).card :=
    by exact_mod_cast card_pos.mpr ⟨_,mem_act_self L (src s) x⟩
  have hp : 0 < u := by linarith
  rw [value,← mul_assoc]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  rw [rate, ← mul_div_assoc, ← mul_div_assoc, mul_one, one_le_div (hp.trans_le (le_max_left _ _))]
  exact max_le (le_mul_of_one_le_right hp.le ha)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hu)

lemma point (hu : 1 ≤ u) (hq : 0 < Fintype.card C)
    (F : Env G L x i → ℝ) (s : Env G L x i) (A : Finset V) :
    u^2 * demand u F A s ≤ F s^2 * Z u A s + u * fee (Fintype.card C) * value u F s := by
  have hq' : 0 ≤ fee (Fintype.card C) :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (by norm_num)
  have h := mul_le_of_le_one_right (mul_nonneg (show 0 ≤ u by linarith)
      (mul_nonneg hq' (vnn u F s))) (one hu s)
  rw [Z,sum_sub_distrib,sum_const,nsmul_eq_mul,tilt,demand]
  unfold value at *
  linarith only [h]

lemma mgf (hu : 1 ≤ u) (hq : 0 < Fintype.card C) (s : Env G L x i) (hA : Indep G A)
    (ha : A ⊆ G.nb x) :
    ∑ t, (experiment (mark G L x i) A 0).P s t * exp (Z u A t) ≤ exp 1 := by
  let X := experiment (G:=G) (mark G L x i) A 0
  refine le_trans ?_ (moment hq (X.P s) (X.nonneg s) available (load u s A)
    (tilt u) (bounds hu) (joint u s hA ha))
  refine sum_le_sum fun t _ => ?_
  rcases (X.nonneg s t).eq_or_lt with e|h
  · change X.P s t * _ ≤ _
    rw [← e, zero_mul,zero_mul]
  · exact le_of_eq (by simp only [Z, fixed u s t hA h]; rfl)

theorem estimate (hu : 1 ≤ u) (hq : 0 < Fintype.card C) (F : Env G L x i → ℝ)
    (hA : Indep G A) (ha : A ⊆ G.nb x) :
    u^2 * (∑ s, demand u F A s) ≤
      condEnt (experiment (mark G L x i) A 0) F +
      u * (fee (Fintype.card C) + 1) * ∑ s, value u F s := by
  let X := experiment (G:=G) (mark G L x i) A 0
  have h := sum_le_sum (s:=univ) fun s _ => exponential (X.P s) F (Z u A)
    (X.nonneg s) (X.stochastic s) (mgf hu hq s hA ha)
  simp only [sum_add_distrib,tot,← X.sum_eq] at h
  have m := sum_le_sum (s:=univ) fun s _ => point hu hq F s A
  have b := sum_le_sum (s:=univ) fun s _ => base hu F s
  rw [sum_add_distrib,← mul_sum,← mul_sum] at m
  rw [← mul_sum] at b
  change _ ≤ condEnt X F + _ at h
  change _ ≤ condEnt X F + _
  linarith only [h,m,b]

end Tilt50
#print axioms Tilt50.mgf
#print axioms Tilt50.estimate
