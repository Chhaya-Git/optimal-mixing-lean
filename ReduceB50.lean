module
public import JointB50

@[expose] public section

/-! Sum the two tests over directed moves. Retain the joint
exceptional mass for later use in the signed estimate. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace ReduceB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open BulkB50 Moves49

def ordinary (G : Network V) (L : V → Finset C) (P ℓ : ℝ) :=
  mass (fun s : LState G L => ¬coarse P ℓ s) ≤ 1/256 * Fintype.card (LState G L)

def weighted (u P ℓ : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (Rates49.field (x:=x) (i:=i) u f) (fun s => ¬coarse P ℓ s)

def lost (u P R ℓ T : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (Rates49.field (x:=x) (i:=i) u f)
    (fun s => ¬JointB50.Data P R ℓ T x s)

lemma point (hl : 10^36 ≤ ℓ) (ht : T ≤ ℓ) (x : V) (s : LState G L) :
    ind (¬ReduceS50.Data P ℓ x s) ≤ ind (¬JointB50.Data P R ℓ T x s) := by
  by_cases h : JointB50.Data P R ℓ T x s
  · have h' : ReduceS50.Data P ℓ x s := ⟨h.1,BulkB50.seen hl ht s h.2⟩
    rw [ind_neg (not_not.mpr h')]
    exact ind_nonneg _
  rw [ind_pos h]
  exact (Copy50.indicator _ _).2

lemma cmp (hl : 10^36 ≤ ℓ) (ht : T ≤ ℓ) (u P R : ℝ) (f : LState G L → ℝ) :
    ReduceS50.weighted u P ℓ f ≤ lost u P R ℓ T f := by
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun s _ => ?_
  exact mul_le_mul_of_nonneg_left (point hl ht x s) (sq_nonneg _)

variable (D : Hyp G A L P R ℓ W T K)
include D

theorem unmarked (hr : regular G L ℓ x) (he : ordinary G L P ℓ) :
    ReduceS50.ordinary G L P ℓ x := by
  have ht := JointB50.test D hr (fun _ => 1)
  rw [CostU50.constant,mul_zero,add_zero] at ht
  have hp := le_of_mul_le_mul_left ht (MarginS50.values D.frame.min D.size).1
  simp only [part,one_pow,one_mul,normSq,sum_const,card_univ,nsmul_eq_mul,mul_one] at hp
  have h1 := sum_le_sum (s:=univ) fun s _ => point (R:=R) (P:=P) D.frame.min D.right x
    (s : LState G L)
  have h2 : (Fintype.card (LState G L):ℝ)/ℓ ≤ 1/256 * Fintype.card (LState G L) := by
    rw [div_le_iff₀ D.frame.pos]
    linarith only [mul_le_mul_of_nonneg_right (show 256 ≤ ℓ by linarith [D.frame.min])
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card (LState G L)))]
  unfold ordinary mass at he
  unfold ReduceS50.ordinary mass
  linarith only [he,hp,h1,h2]

theorem aggregate (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hr : ∀ x i, regular G (mark G L x i) ℓ x)
    {u : ℝ} (hu : 1 ≤ u) (f : LState G L → ℝ) :
    beta V ℓ * lost u P R ℓ T f ≤
      beta V ℓ * (weighted u P ℓ f + Rates49.energy u f /ℓ) +
      8 * exp ℓ * (2*u * Derivative49.form u f (fun _ _ => 1)) := by
  have dm (x : V) (i : ↥(L x)) : Hyp G A (mark G L x i) P R ℓ W T K :=
    {D with frame := Moves49.frame D.frame hban x i}
  have ht := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    (JointB50.test (dm x i) (hr x i) (Rates49.field u f)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (CostU50.field hu (Rates49.field (x:=x) (i:=i) u f)) (by positivity)))
  simp only [sum_add_distrib,← mul_sum,← sum_div,Rates49.total] at ht
  simp only [Derivative49.form,one_mul]
  exact ht

end ReduceB50
#print axioms ReduceB50.unmarked
#print axioms ReduceB50.aggregate
