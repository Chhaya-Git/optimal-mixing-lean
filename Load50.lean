module
public import Exponential50

@[expose] public section

/-! Joint vacancy for sets of colours in a product redraw. The rate
at a neighbour is that of its original list. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Rare44
namespace Load50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {i : ↥(L x)} {A : Finset V}

def load (u : ℝ) (s : Env G L x i) (A : Finset V) (j : C) :=
  ∑ y ∈ A, if j ∈ act (mark G L x i) s y then rate u y (src s) else 0

def available (s : Env G L x i) := act L (src s) x

lemma subset (s : Env G L x i) (y : V) : act (mark G L x i) s y ⊆ act L (src s) y := by
  intro c hc
  obtain ⟨ha,hb⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨?_,hb⟩
  unfold mark at ha
  split at ha
  · exact (mem_erase.mp ha).2
  exact ha

lemma bound (u : ℝ) (s : Env G L x i) (y : V) :
    rate u y (src s) ≤ 1 / ((act (mark G L x i) s y).card:ℝ) :=
  one_div_le_one_div_of_le (size s y) ((Nat.cast_le.mpr (card_le_card (subset s y))).trans
    (le_max_right _ _))

lemma colour (u : ℝ) (s : Env G L x i) (y : V) (J : Finset C) :
    (((act (mark G L x i) s y).filter (fun c => c ∉ J)).card:ℝ) /
      (act (mark G L x i) s y).card ≤
      exp (-(∑ j ∈ J, if j ∈ act (mark G L x i) s y then rate u y (src s) else 0)) := by
  let B := act (mark G L x i) s y
  have hcard : ((B.filter (fun c => c ∉ J)).card:ℝ) + (J ∩ B).card = B.card := by
    have e : B.filter (fun c => c ∉ J) = B \ J := by ext; simp
    rw [e,inter_comm J B]
    exact_mod_cast card_sdiff_add_card_inter B J
  rw [← sum_filter, filter_mem_eq_inter, sum_const,nsmul_eq_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hp : 0 < (B.card:ℝ) := size s y
  have h := mul_le_mul_of_nonneg_left (bound u s y) (Nat.cast_nonneg (α:=ℝ) (J ∩ B).card)
  rw [← mul_div_assoc,mul_one] at h
  change ((B.filter (fun c => c ∉ J)).card:ℝ) / B.card ≤
    -((J ∩ B).card * rate u y (src s)) + 1
  rw [div_le_iff₀ hp]
  rw [le_div_iff₀ hp] at h
  linarith only [h,hcard]

lemma fixed (u : ℝ) (s t : Env G L x i) (hA : Indep G A)
    (hp : 0 < (experiment (mark G L x i) A 0).P s t) (j : C) :
    load u t A j = load u s A j := by
  have ho := (Telescope49.support hA hp).1
  refine sum_congr rfl fun y hy => ?_
  have e : act L (src t) y = act L (src s) y := act_congr L hA hy ho
  simp only [act_congr _ hA hy ho,rate,e]

theorem joint (u : ℝ) (s : Env G L x i) (hA : Indep G A) (ha : A ⊆ G.nb x)
    (J : Finset C) :
    (experiment (mark G L x i) A 0).hit (fun t => J ⊆ available t) s ≤
      exp (-(∑ j ∈ J, load u s A j)) := by
  let L' := mark G L x i
  have hsub : ∀ t : Env G L x i, J ⊆ available t →
      ∀ y ∈ (univ : Finset ↥A), t.1.val y.val ∉ J := by
    intro t ht y _ hc
    exact (mem_filter.mp (ht hc)).2 _ (ha y.2) rfl
  refine (Marked44.hit_mono (experiment L' A 0) hsub s).trans ?_
  rw [product_law L' 0 hA s (fun _ c => c ∉ J) univ]
  unfold load
  rw [sum_comm, ← sum_neg_distrib, Real.exp_sum, ← Finset.prod_coe_sort A]
  refine prod_le_prod₀ (fun _ _ => by positivity) (fun y _ => ?_)
  simp only [eff,skip,Nat.not_lt_zero,ite_false]
  convert colour u s y J using 1
  congr 2
  apply congrArg Finset.card
  ext c
  simp [L']

end Load50
#print axioms Load50.fixed
#print axioms Load50.joint
