module
public import Variance100
public import CostU50

@[expose] public section

/-! The incidence comparison for the marked family. Every experiment
fixes the mark, so no variance at the mark is charged. -/
noncomputable section
open scoped Classical
open Finset Redraw48 Independent44
namespace PaperB.Redraw93

variable {I V C : Type*} [Fintype I] [Fintype V] [Fintype C]
    {G : Network V} {L : V → Finset C} {b : ℝ} {x : V}

/-- Each unmarked site occurs in at most b of the chosen sets. -/
theorem incidence100 (A : I → Finset V) (hx : ∀ i, x ∉ A i)
    (hb : ∀ y, ((univ.filter fun i => y ∈ A i).card:ℝ) ≤ b)
    (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ i, ∑ y ∈ A i, f y) ≤ b * ∑ y ∈ univ.erase x, f y := by
  calc
    _ = ∑ i, ∑ y ∈ univ.erase x, if y ∈ A i then f y else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      apply congrArg (fun S : Finset V => ∑ y ∈ S, f y)
      ext y
      simp only [mem_filter,mem_erase,mem_univ,and_true]
      exact ⟨fun hy => ⟨fun h => hx i (h ▸ hy),hy⟩,fun hy => hy.2⟩
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hb y) (hf y)

theorem edge100_cost (K : I → LState G L → LState G L → ℝ)
    (hK : ∀ i s t, 0 ≤ K i s t) (hrow : ∀ i s, ∑ t, K i s t = 1)
    (hsym : ∀ i s t, K i s t = K i t s)
    (A : I → Finset V) (hi : ∀ i, Indep G (A i))
    (hx : ∀ i, x ∉ A i) (hb : ∀ y, ((univ.filter fun i => y ∈ A i).card:ℝ) ≤ b)
    (hoff : ∀ i s t, 0 < K i s t → ∀ y ∉ A i, s.1.val y = t.1.val y)
    (F : LState G L → ℝ) :
    (∑ i, edge100 (K i) F) ≤ 2 * b * CostU50.cost x F := by
  refine le_trans (sum_le_sum fun i _ =>
    edge100_indep (K i) (hK i) (hrow i) (hsym i) (A i) (hi i) (hoff i) F) ?_
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (incidence100 A hx hb (fun y => condVar (experiment L {y} 0) F)
      (fun _ => CostU50.nn _ _)) (by norm_num)

/-- The same bound applies to a scalar test of a single site or a
neighbourhood. In the two cases take b = 1 or b = d, respectively. -/
theorem pairs100_cost (K : I → LState G L → LState G L → ℝ)
    (Y : I → LState G L → ℝ)
    (hK : ∀ i s t, 0 ≤ K i s t) (hrow : ∀ i s, ∑ t, K i s t = 1)
    (hsym : ∀ i s t, K i s t = K i t s)
    (A : I → Finset V) (hi : ∀ i, Indep G (A i))
    (hx : ∀ i, x ∉ A i) (hb : ∀ y, ((univ.filter fun i => y ∈ A i).card:ℝ) ≤ b)
    (hoff : ∀ i s t, 0 < K i s t → ∀ y ∉ A i, s.1.val y = t.1.val y)
    (hY : ∀ i s, 0 ≤ Y i s ∧ Y i s ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (hosc : ∀ i s t, 0 < K i s t →
      |drift100 K Y s - drift100 K Y t| + |height100 K Y s - height100 K Y t| ≤ e)
    (F : LState G L → ℝ) :
    ∑ s, F s ^ 2 * drift100 K Y s ^ 2 / height100 K Y s ≤
      8 * b * CostU50.cost x F + e * normSq F := by
  refine (pairs100 K Y hK hrow hsym hY he hosc F).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (edge100_cost K hK hrow hsym A hi hx hb hoff F)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

end PaperB.Redraw93
#print axioms PaperB.Redraw93.incidence100
#print axioms PaperB.Redraw93.edge100_cost
#print axioms PaperB.Redraw93.pairs100_cost
