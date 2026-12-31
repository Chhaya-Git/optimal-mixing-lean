module
public import Witness48

@[expose] public section

/-! Telescope a squared increment along the actual redraw of an
independent set. In each term the terminal multiplier may be bounded
using the two states at that step and their agreement with the end
outside the whole block. Reversibility combines the two orientations. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48
namespace Telescope49
set_option maxHeartbeats 1500000
variable {Ω : Type*} [Fintype Ω]

def cost (X : Experiment Ω) (c : Ω → Ω → ℝ) := ∑ s, ∑ t, X.P s t * c s t

lemma rev (X : Experiment Ω) (c : Ω → Ω → ℝ) (hs : ∀ s t, X.P s t = X.P t s) :
    cost X (fun s t => c s t + c t s) = 2 * cost X c := by
  have h : (∑ s, ∑ t, X.P s t * c t s) = cost X c := by
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hs t s]
  simp only [cost, mul_add, sum_add_distrib, two_mul]
  rw [h]
  rfl

theorem split (X Y Z : Experiment Ω) (Q F : Ω → ℝ) (c : Ω → Ω → ℝ)
    (h : ∀ s u, Z.P s u = ∑ t, X.P s t * Y.P t u)
    (hq : ∀ u, 0 ≤ Q u)
    (hc : ∀ s t u, 0 < X.P s t → 0 < Y.P t u → Q u * |F t^2 - F s^2| ≤ c s t) :
    change Z Q F ≤ cost X c + change Y Q F := by
  have eq (s : Ω) : (∑ u, Z.P s u * Q u * |F u ^ 2 - F s ^ 2|) =
      ∑ t, X.P s t * ∑ u, Y.P t u * (Q u * |F u ^ 2 - F s ^ 2|) := by
    simp only [h, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have step (s t : Ω) (hp : 0 < X.P s t) :
      (∑ u, Y.P t u * (Q u * |F u ^ 2 - F s ^ 2|)) ≤
        c s t + ∑ u, Y.P t u * Q u * |F u ^ 2 - F t ^ 2| := by
    have ht : c s t = ∑ u, Y.P t u * c s t := by rw [← sum_mul, Y.stochastic, one_mul]
    rw [ht, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rcases (Y.nonneg t u).eq_or_lt with h0|hu
    · rw [← h0, zero_mul, zero_mul, zero_mul, zero_mul, zero_add]
    rw [mul_assoc, ← mul_add]
    have h' := mul_le_mul_of_nonneg_left (abs_sub_le (F u ^ 2) (F t ^ 2) (F s ^ 2)) (hq u)
    rw [mul_add, add_comm] at h'
    exact mul_le_mul_of_nonneg_left (h'.trans (add_le_add (hc s t u hp hu) le_rfl)) hu.le
  rw [change, cost, change, X.sum_eq (fun t => ∑ u, Y.P t u * Q u * |F u ^ 2 - F t ^ 2|),
    ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [eq, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add]
  rcases (X.nonneg s t).eq_or_lt with h0|hp
  · rw [← h0, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (step s t hp) hp.le

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {m : ℕ} {B A : Finset V}

lemma reversible (A : Finset V) (m : ℕ) (s t : LState G L) :
    (experiment L A m).P s t = (experiment L A m).P t s := by
  unfold experiment
  rw [Fibre44.redraw_P, Fibre44.redraw_P]
  by_cases he : lab L A m t = lab L A m s
  · rw [Fibre44.size_congr _ he, ind_pos he, ind_pos he.symm]
  · rw [ind_neg he, ind_neg (Ne.symm he), zero_div, zero_div]

lemma support (hi : Indep G A) {s t : LState G L}
    (hp : 0 < (experiment L A m).P s t) :
    (∀ v ∉ A, t.1.val v = s.1.val v) ∧ ∀ y ∈ A, t.1.val y ∈ eff L m s y := by
  rw [← lab_eq_iff L hi m]
  by_contra h
  rw [experiment, Fibre44.redraw_P, ind_neg h, zero_div] at hp
  exact lt_irrefl _ hp

omit [Fintype V] in
lemma single (G : Network V) (y : V) : Indep G {y} := by
  intro v hv w hw hw'
  simp only [mem_singleton] at hv hw'
  subst v w
  exact G.loopless y hw

def site (L : V → Finset C) (m : ℕ) (c : V → LState G L → LState G L → ℝ) (y : V) :=
  cost (experiment L {y} m) (c y)

theorem block (Q F : LState G L → ℝ) (c : V → LState G L → LState G L → ℝ)
    (hq : ∀ u, 0 ≤ Q u)
    (hc : ∀ y ∈ B, ∀ s t u, 0 < (experiment L {y} m).P s t →
      (∀ v ∉ B, u.1.val v = t.1.val v) →
      Q u * |F t^2 - F s^2| ≤ c y s t + c y t s)
    (hi : Indep G A) (ha : A ⊆ B) :
    change (experiment L A m) Q F ≤ 2 * ∑ y ∈ A, site L m c y := by
  induction A using Finset.induction_on with
  | empty =>
    rw [sum_empty, mul_zero, change]
    refine sum_nonpos fun s _ => sum_nonpos fun t _ => ?_
    rcases ((experiment L ∅ m).nonneg s t).eq_or_lt with h0|hp
    · rw [← h0, zero_mul, zero_mul]
    have he : t = s := Subtype.ext (Subtype.ext (funext fun v =>
      (support hi hp).1 v (notMem_empty _)))
    rw [he, sub_self, abs_zero, mul_zero]
  | @insert y A hy ih =>
    have hu : Indep G (A ∪ {y}) := by simpa [union_comm] using hi
    have hd : Disjoint A {y} := disjoint_singleton_right.mpr hy
    have hi' := Split45.indep_mono hi (subset_insert _ _)
    have sub := (subset_insert y A).trans ha
    rw [sum_insert hy, mul_add, show insert y A = A ∪ {y} by simp]
    refine (split _ _ _ Q F (fun s t => c y s t + c y t s)
      (Split45.split_P L m hu hd) hq (fun s t u hp hp' =>
        hc y (ha (mem_insert_self _ _)) s t u hp (fun v hv =>
          (support hi' hp').1 v (fun h => hv (sub h))))).trans ?_
    rw [rev _ (c y) (reversible _ _)]
    exact add_le_add le_rfl (ih hi' sub)

end Telescope49
#print axioms Telescope49.split
#print axioms Telescope49.block
