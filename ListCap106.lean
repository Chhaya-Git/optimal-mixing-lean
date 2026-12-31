module
public import MarkBound106
public import GrowListWeights102v103

@[expose] public section

/-! Keep the original four-level weights as a nonnegative majorant.
Their coefficient sums only use the size and branching bounds for
the directed neighbourhoods. -/
noncomputable section
open scoped Classical
open Finset Real PaperB High105 Square50
namespace HighWeights106
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K : ℝ}
open WideWeights102 (tc_nonneg cc_nonneg)
section
variable (H : Frame G L ℓ K)
include H
open Weights49
omit [Fintype V] in
lemma rate_nn : 0 ≤ Graph48.rate (Fintype.card C) ℓ := by
  have h : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast H.hq
  exact div_nonneg (add_nonneg (Real.log_nonneg h) (by norm_num)) (Terminal48.b_pos H.pos).le

lemma nn (x y : V) : 0 ≤ frac G (Fintype.card C) ℓ x y := by
  simp only [frac, linear]
  have p (v : V) : 0 ≤ (if v = y then (1:ℝ) else 0) := by split <;> norm_num
  exact add_nonneg (mul_nonneg (rate_nn H) (sum_nonneg fun i _ =>
    mul_nonneg (tc_nonneg G ℓ x i) (sum_nonneg fun _ _ => p _)))
    (mul_nonneg (by norm_num) (sum_nonneg fun z _ => sum_nonneg fun a _ =>
      mul_nonneg (cc_nonneg G ℓ x z a) (mul_nonneg (Near48.nn _ _ _ _ _)
        (mul_nonneg (rate_nn H) (sum_nonneg fun _ _ => p _)))))

lemma nonneg (A : Network V) (x y : V) :
    0 ≤ Feasible49.weight A G (Fintype.card C) ℓ x y := by
  unfold Feasible49.weight; split_ifs; exact zero_le_one; exact nn H _ _

end
lemma actual (H : Frame G L ℓ K) (hsub : ∀ x, G.nb x ⊆ A.nb x) :
    Weights G (Feasible49.weight A G (Fintype.card C) ℓ) := by
  refine ⟨nonneg H A, fun x => ?_,fun x y hy => ?_⟩
  · exact ite_eq_left (Feasible49.near A x (mem_insert_self _ _))
  · exact ite_eq_left (Feasible49.near A x (mem_insert_of_mem (hsub x hy)))

end HighWeights106
end

/-! Deterministic weights for the local derivative terms. The formula
uses the free graph and the palette size. Neither the current lists nor
the prescribed colours enter it. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Shape45 Geometry45
open Spectral45 Rates49 Redraw48
namespace HighListWeights106
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} {x y z : V}

open Weights49 (Walk tc cc linear frac cap noise expand)
open HighWeights106 (rate_nn)

variable (H : High105.Frame G L ℓ K)
include H

lemma tc_sum (x : V) : ∑ i, tc G ℓ x i ≤ Weights49.walkSum ℓ := by
  let St := High105.setup H x
  have h := St.toLevels.terminal_family_coef 4 (exp ℓ) (exp_pos ℓ).le
    (St.card_C_le (exp ℓ) H.deg) (x,x)
  rw [Fintype.sum_option] at h
  change 1 + (∑ i, tc G ℓ x i) ≤ 1 + Weights49.walkSum ℓ at h
  exact le_of_add_le_add_left h

lemma cc_sum (x z : V) : ∑ a, cc G ℓ x z a ≤ Centre48.limit ℓ := by
  let St := High105.setup H x
  have eq (a : Centre48.Index V) : cc G ℓ x z a =
      St.toLevels.centreCoef 4 (Size45.D ℓ) (z,z) a := by
    rcases a with _|⟨_,_⟩ <;> rfl
  simp only [eq]
  exact St.toLevels.centre_family_coef 4 _ St.D0_pos_real
    (exp ℓ) (exp_pos ℓ).le (St.card_C_le (exp ℓ) H.deg) (z,z)

lemma near_bound (x : V) {c : ℝ} (hc : 0 ≤ c) :
    (2 * ∑ z ∈ Near48.ball G 32 x, ∑ a, cc G ℓ x z a *
      (Near48.W G ℓ 32 x z * c)) ≤
      2 * (Operator49.wrow ℓ 32 * (Centre48.limit ℓ * c)) := by
  have hlim : 0 ≤ Centre48.limit ℓ := by unfold Centre48.limit; positivity
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Near48.row G ℓ H.deg 32 x) (mul_nonneg hlim hc))) (by norm_num)
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul, mul_left_comm (Near48.W _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (cc_sum H x z)
    (mul_nonneg (Near48.nn _ _ _ _ _) hc)

lemma upper (x : V) (g : V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ u p, ∑ y ∈ U G u p x, g y ≤ c) :
    linear G (Fintype.card C) ℓ x g ≤ cap (Fintype.card C) ℓ * c := by
  have hb z a : ∑ y ∈ Graph48.block G x z a, g y ≤ c := by
    rcases a with _|⟨_,g,p⟩
    · exact hu z z
    · exact hu g p
  simp only [linear, Weights49.cap, add_mul, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (rate_nn H))
    (le_trans ?_ (near_bound H x (mul_nonneg (rate_nn H) hc)))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (tc_sum H x) hc)
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu _ _)
      (WideWeights102.tc_nonneg G ℓ x i)
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb z a) (rate_nn H)) (Near48.nn _ _ _ _ _))
          (WideWeights102.cc_nonneg G ℓ x z a)) (by norm_num)

theorem entry (x y : V) : frac G (Fintype.card C) ℓ x y ≤ cap (Fintype.card C) ℓ := by
  refine (upper H x (fun v => if v = y then 1 else 0) zero_le_one ?_).trans_eq (mul_one _)
  intro u p
  rw [sum_ite_eq']
  split <;> norm_num

theorem row (x : V) : ∑ y, frac G (Fintype.card C) ℓ x y ≤
    cap (Fintype.card C) ℓ * (exp ℓ)^2 := by
  have h := upper H x (fun _ => 1) (sq_nonneg (exp ℓ))
    (by
      intro u p
      have hs : ((I G u p x).card : ℝ) ≤ exp ℓ :=
        (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (H.deg u)
      have hy : ∀ y, ((Y G u y).card : ℝ) ≤ exp ℓ :=
        fun y => (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (H.deg y)
      rw [sq]
      simpa [Shape45.U] using (Volume48.union_size (I G u p x) _ hy).trans
        (mul_le_mul_of_nonneg_right hs (exp_pos _).le))
  rw [expand] at h
  simpa only [mul_one] using h

end HighListWeights106
end

/-! Cap the local coefficients at the mandatory sites, including
ambient distance two. Bound the row even when the free graph is
obtained by deleting edges from the ambient graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
open Spectral45 Rates49 Redraw48 Weights49 Flags.Secant.Adaptive
namespace HighListFeasible106
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {x y : V} {i : ↥(L x)}

open Feasible49 (weight near bound off avoid)
open HighWeights106 (nonneg)

variable (H : High105.Frame G L ℓ K)
    (hc : cap (Fintype.card C) ℓ ≤ 1)
include H

include hc in
lemma dominates (A : Network V) (x y : V) : frac G (Fintype.card C) ℓ x y ≤
    weight A G (Fintype.card C) ℓ x y := by
  unfold weight; split_ifs; exact (HighListWeights106.entry H _ _).trans hc; exact le_rfl

include hc in
theorem feasible_weight (hd : ∀ y, ((A.nb y).card : ℝ) ≤ exp ℓ)
    {m : ℕ} (hm : bound (Fintype.card C) ℓ ≤ m) (U : Finset V) :
    feasible A.near U m (weight A G (Fintype.card C) ℓ) := by
  intro x
  let w := weight A G (Fintype.card C) ℓ x
  have one : ∀ y ∈ A.near x, w y = 1 := fun y h => ite_eq_left (near A x h)
  refine ⟨fun y _ => ⟨nonneg H _ _ _,?_⟩,fun y hy => one _ (mem_inter.mp hy).2,?_⟩
  · unfold weight; split_ifs; exact le_rfl; exact (HighListWeights106.entry H _ _).trans hc
  have hrow : ∑ y, w y ≤ bound (Fintype.card C) ℓ := by
    have h := (PaperB.Weights.cap (Near48.ball A 2 x) _ (HighWeights106.nn H x)
      (fun y => (HighListWeights106.entry H x y).trans hc)).2
    exact h.trans (add_le_add (Volume45.ball_card _ hd x 2) (HighListWeights106.row H x))
  have eq : (∑ y ∈ A.near x, w y) = ((A.near x).card : ℝ) := by
    rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
  rw [← eq]
  refine le_trans ?_ (hrow.trans hm)
  rw [← sum_union (by exact disjoint_sdiff_self_right : Disjoint (A.near x) (U \ A.near x))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nonneg H _ _ _)

end HighListFeasible106
end

#print axioms HighWeights106.rate_nn
#print axioms HighWeights106.nn
#print axioms HighWeights106.nonneg
#print axioms HighWeights106.actual
#print axioms HighListWeights106.entry
#print axioms HighListWeights106.row
#print axioms HighListFeasible106.dominates
#print axioms HighListFeasible106.feasible_weight
