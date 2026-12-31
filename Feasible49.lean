module
public import Weights49
public import Derivative49

@[expose] public section

/-! Cap the local coefficients at the mandatory sites, including
ambient distance two. Bound the row even when the free graph is
obtained by deleting edges from the ambient graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
open Spectral45 Rates49 Redraw48 Weights49 Flags.Secant.Adaptive
namespace Feasible49
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {x y : V} {i : ↥(L x)}

def weight (A G : Network V) (q : ℕ) (ℓ : ℝ) (x y : V) :=
  if y ∈ Near48.ball A 2 x then 1 else frac G q ℓ x y

def bound (q : ℕ) (ℓ : ℝ) := (1 + exp ℓ)^2 + cap q ℓ * (exp ℓ)^2

lemma off (G : Network V) (q : ℕ) (ℓ : ℝ) (x : V) : frac G q ℓ x x = 0 := by
  have h (u p : V) : (∑ v ∈ Shape45.U G u p x, if v = x then (1:ℝ) else 0) = 0 := by
    rw [sum_ite_eq', ite_eq_right (fun h => (Shape45.U_avoids G h).2.2 rfl)]
  have e z a : (∑ v ∈ Graph48.block G x z a, if v = x then (1:ℝ) else 0) = 0 := by
    rcases a with _|⟨_,g,p⟩
    · exact h z z
    · exact h g p
  simp only [frac, linear, h, e, mul_zero, sum_const_zero, add_zero]

lemma near (A : Network V) (x : V) : A.near x ⊆ Near48.ball A 2 x := by
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases mem_insert.mp hv with rfl|h
  · exact mono (by decide) ((reach_zero _ _ _).mpr rfl)
  exact mono (by decide) (step ((reach_zero _ _ _).mpr rfl) ((A.sym _ _).mp h))

omit [Fintype V] in
lemma avoid (G : Network V) (x : V) (y : V) (hy : y ∈ Shape45.S G x x x) : y ≠ x :=
  (mem_filter.mp hy).2.1

variable (H : Frame G L ℓ K)
    (hc : cap (Fintype.card C) ℓ ≤ 1)
include H

lemma nonneg (A : Network V) (x y : V) :
    0 ≤ weight A G (Fintype.card C) ℓ x y := by
  unfold weight; split_ifs; exact zero_le_one; exact Weights49.nn H _ _

include hc in
lemma dominates (A : Network V) (x y : V) : frac G (Fintype.card C) ℓ x y ≤
    weight A G (Fintype.card C) ℓ x y := by
  unfold weight; split_ifs; exact (entry H _ _).trans hc; exact le_rfl

include hc in
theorem feasible_weight (hd : ∀ y, ((A.nb y).card : ℝ) ≤ exp ℓ)
    {m : ℕ} (hm : bound (Fintype.card C) ℓ ≤ m) (U : Finset V) :
    feasible A.near U m (weight A G (Fintype.card C) ℓ) := by
  intro x
  let w := weight A G (Fintype.card C) ℓ x
  have one : ∀ y ∈ A.near x, w y = 1 := fun y h => ite_eq_left (near A x h)
  refine ⟨fun y _ => ⟨nonneg H _ _ _,?_⟩,fun y hy => one _ (mem_inter.mp hy).2,?_⟩
  · unfold weight; split_ifs; exact le_rfl; exact (entry H _ _).trans hc
  have hrow : ∑ y, w y ≤ bound (Fintype.card C) ℓ := by
    have h := (PaperB.Weights.cap (Near48.ball A 2 x) _ (Weights49.nn H x)
      (fun y => (entry H x y).trans hc)).2
    exact h.trans (add_le_add (Volume45.ball_card _ hd x 2) (row H x))
  have eq : (∑ y ∈ A.near x, w y) = ((A.near x).card : ℝ) := by
    rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one]
  rw [← eq]
  refine le_trans ?_ (hrow.trans hm)
  rw [← sum_union (by exact disjoint_sdiff_self_right : Disjoint (A.near x) (U \ A.near x))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nonneg H _ _ _)

include hc in
theorem local_bound (hsub : ∀ y, G.nb y ⊆ A.nb y) (hκ : 1 ≤ κ) (F : Env G L x i → ℝ) :
    2 * Graph48.localSum (mark G L x i) ℓ F (Shape45.S G x x x) +
      (∑ y, frac G (Fintype.card C) ℓ x y *
        condVar (experiment (mark G L x i) {y} (lim ℓ)) F) ≤
      300 * κ * ∑ y ∈ univ.erase x, weight A G (Fintype.card C) ℓ x y *
        Derivative49.site (κ*ℓ) F y := by
  let v y := condVar (experiment (mark G L x i) {y} (lim ℓ)) F
  let w := weight A G (Fintype.card C) ℓ x
  let B := ∑ y ∈ univ.erase x, w y * v y
  have hv y : 0 ≤ v y :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
      ((experiment _ _ _).nonneg _ _) (sq_nonneg _)
  have first : Graph48.localSum (mark G L x i) ℓ F (Shape45.S G x x x) ≤ B := by
    have sub : Shape45.S G x x x ⊆ univ.erase x :=
      fun y hy => mem_erase.mpr ⟨avoid G x y hy, mem_univ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun y _ _ => mul_nonneg (nonneg H A x y) (hv y)))
    refine sum_le_sum fun y hy => ?_
    have one : w y = 1 := ite_eq_left (near A x (mem_insert_of_mem
      (hsub x (Shape45.S_sub G x x x hy))))
    change v y ≤ w y * v y
    rw [one, one_mul]
  have more : (∑ y, frac G (Fintype.card C) ℓ x y * v y) ≤ B := by
    rw [← add_sum_erase _ _ (mem_univ x), off, zero_mul, zero_add]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (dominates H hc A x y) (hv y)
  refine (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 2)) more).trans ?_
  rw [show 2 * B + B = 3 * B by ring, show 300 * κ = 3 * (100 * κ) by ring, mul_assoc 3]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Derivative49.variance H.pos hκ F y) (nonneg H A x y)

end Feasible49
#print axioms Feasible49.feasible_weight
#print axioms Feasible49.local_bound
