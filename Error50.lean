module
public import Descent50

@[expose] public section

/-! The rate error summed on all legal squares. Its coefficient
in front of each derivative or diagonal term is explicit. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49
open Exponential50 Load50 Tilt50 Frame45 Square50
namespace Error50
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {i : ↥(L x)} {u ℓ K κ : ℝ} {w : V → V → ℝ}

lemma count (u : ℝ) (f : LState G L → ℝ) :
    error u f = ∑ x, ∑ i : ↥(L x), Descent50.cost (x:=x) (i:=i) u (field u f) := by
  refine sum_congr rfl fun x _ => ?_
  unfold Descent50.cost
  rw [sum_comm (s:=univ) (t:=G.nb x)]
  refine sum_congr rfl fun y hy => ?_
  have ne : x ≠ y := fun e => G.loopless x (by subst y; exact hy)
  rw [Local50.defect, ← Cells50.mark_sum ne]
  refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [Local50.err, Scalar50.error, Descent50.changed, Descent50.base, field_sq]
  split_ifs <;> ring

lemma values (u : ℝ) (f : LState G L → ℝ) :
    Graph49.diagonal u f = ∑ x, ∑ i : ↥(L x), ∑ s : Env G L x i, value u (field u f) s := by
  rw [Graph49.diagonal, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [value,available,field_sq]
  exact (moves x (fun s t => ((act L s x).card : ℝ) * rate u x s *
    (rate u x s * (f t - f s)^2))).symm

lemma neighbours (hw : Weights G w) (u : ℝ) (F : Env G L x i → ℝ) :
    ∑ y ∈ G.nb x, Derivative49.site u F y ≤
      ∑ y ∈ univ.erase x, w x y * Derivative49.site u F y := by
  have sub : G.nb x ⊆ univ.erase x :=
    fun y hy => mem_erase.mpr ⟨fun e => G.loopless x (by subst y; exact hy),mem_univ _⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (fun y _ _ => mul_nonneg (hw.nn x y) (Star50.site_nn u F y)))
  exact le_of_eq (sum_congr rfl fun y hy => by rw [hw.edge x y hy,one_mul])

lemma per_mark (H : Frame G L ℓ K) (hu : 1 ≤ u) (hw : Weights G w) (F : Env G L x i → ℝ) :
    u^2 * Descent50.cost u F ≤
      (18*u*fee (Fintype.card C) + 2) * (∑ y ∈ univ.erase x, w x y * Derivative49.site u F y) +
      9*u*(fee (Fintype.card C)+5) * ∑ s, value u F s := by
  have hn := (Scale49.of_frame H).log_nn
  have h : 0 ≤ 18*u*fee (Fintype.card C) + 2 := by unfold fee; positivity
  linarith only [Descent50.combined hu F, Star50.estimate H hu F,
    mul_le_mul_of_nonneg_left (neighbours hw u F) h]

theorem aggregate (H : Frame G L ℓ K) (hu : 1 ≤ u) (hw : Weights G w)
    (f : LState G L → ℝ) :
    u^2 * error u f ≤ (18*u*fee (Fintype.card C) + 2) * Derivative49.form u f w +
      9*u*(fee (Fintype.card C)+5) * Graph49.diagonal u f := by
  rw [count, values, Derivative49.form]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by
    simpa only [mul_sum] using per_mark H hu hw (field u f)

end Error50
#print axioms Error50.count
#print axioms Error50.aggregate
