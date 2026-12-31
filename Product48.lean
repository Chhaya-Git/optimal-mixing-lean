module
public import Projection48

@[expose] public section

/-! Tensorisation of entropy and variance on a simultaneously redrawn
independent set of an arbitrary finite list graph. Every singleton test
uses the same skip threshold as the block. -/
noncomputable section
open scoped Classical
open Real Finset Rare44 Draw44 Flags PaperB Independent44
open Redraw48 Projection48
namespace Product48
set_option maxHeartbeats 1500000
variable {Ω : Type*} [Fintype Ω]

lemma ent_eq (X : Experiment Ω) (F : Ω → ℝ) :
    condEnt X F = loss plog X (fun t => F t ^ 2) := by
  unfold condEnt loss ent
  rw [sum_sub_distrib, X.sum_eq (fun t => plog (F t ^ 2))]
  rfl

lemma var_eq (X : Experiment Ω) (F : Ω → ℝ) :
    condVar X F = loss (fun r => r ^ 2) X F := by
  unfold condVar loss
  rw [X.sum_eq (fun t => F t ^ 2), ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp_rw [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← mul_assoc, mul_right_comm (X.P s _) 2, ← sum_mul, X.stochastic]
  change _ - tot (X.P s) F * 2 * _ + _ = _ - tot (X.P s) F ^ 2
  ring

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  (L : V → Finset C) (m : ℕ)

lemma empty (f : LState G L → ℝ) :
    Draw44.expect (experiment L ∅ m) f = f := by
  funext s
  have hI : Indep G ∅ := by intro v hv; simp at hv
  have hp (t : LState G L) :
      (experiment L ∅ m).P s t = if t = s then 1 else 0 := by
    rw [Split45.P_form L m hI, prod_empty, div_one]
    by_cases h : t = s
    · subst t; rw [ite_eq_left rfl, ind_pos]; simp
    · rw [ite_eq_right h, ind_neg]
      intro hc
      exact h (Subtype.ext (Subtype.ext (funext fun v => hc.1 v (notMem_empty _))))
  simp [Draw44.expect, hp]

lemma split {A D : Finset V} (hI : Indep G (A ∪ D)) (hd : Disjoint A D)
    (f : LState G L → ℝ) :
    Draw44.expect (experiment L D m) (Draw44.expect (experiment L A m) f) =
      Draw44.expect (experiment L (A ∪ D) m) f ∧
    Draw44.expect (experiment L A m) (Draw44.expect (experiment L D m) f) =
      Draw44.expect (experiment L (A ∪ D) m) f := by
  refine ⟨funext fun s => (Split45.split_expect L m hI hd s f).symm, ?_⟩
  rw [union_comm A D] at hI ⊢
  exact funext fun s => (Split45.split_expect L m hI hd.symm s f).symm

/-- The two costs are bounded by sums of single-site costs, with no
loss in the number of active vertices or the number of skipped ones. -/
theorem both (F : LState G L → ℝ) (A : Finset V) (hI : Indep G A) :
    condEnt (experiment L A m) F ≤ ∑ y ∈ A, condEnt (experiment L {y} m) F ∧
    condVar (experiment L A m) F ≤ ∑ y ∈ A, condVar (experiment L {y} m) F := by
  simp_rw [ent_eq, var_eq]
  induction A using Finset.induction_on with
  | empty => simp [loss, empty]
  | @insert y A hy ih =>
    have hs : Indep G (A ∪ {y}) := by simpa [union_comm] using hI
    have hd : Disjoint A {y} := disjoint_singleton_right.mpr hy
    have hh := ih (Split45.indep_mono hI (subset_insert _ _))
    obtain ⟨a,b⟩ := split L m hs hd (fun t => F t ^ 2)
    obtain ⟨c,d⟩ := split L m hs hd F
    rw [sum_insert hy, sum_insert hy, show insert y A = A ∪ {y} by simp]
    constructor
    · refine (ent_split (lab L {y} m) (experiment L A m) (experiment L (A ∪ {y}) m)
        (fun t => F t ^ 2) (fun t => sq_nonneg _) a b).trans ?_
      rw [add_comm]; exact add_le_add le_rfl hh.1
    · refine (var_split (lab L {y} m) (experiment L A m) (experiment L (A ∪ {y}) m)
        F c d).trans ?_
      rw [add_comm]; exact add_le_add le_rfl hh.2

end Product48
#print axioms Product48.both
