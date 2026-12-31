module
public import RetainStep107
public import Cover87
public import Equal86

@[expose] public section

/-! Coverage of rows in a product word measure is an ordinary coupon test on
the row marginal. Any previously seen rows may be supplied as initial counts. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Penalty87
set_option maxHeartbeats 1400000
variable {A : Type*} [Fintype A] {q d : ℕ}

theorem chance_cons (t : A → ℝ) (E : (Fin (d+1) → A) → Prop) :
    chance E t = ∑ a, t a * chance (fun z : Fin d → A => E (Fin.cons a z)) t := by
  unfold chance
  rw [← Equiv.sum_comp (Fin.consEquiv (n:=d) (fun _ => A)),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [wordWeight,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp only [mul_ite,mul_zero]
  rfl

def rowEvent (R : Finset (Fin q)) (N : Fin q → ℕ) (z : Fin d → Cell q) :=
  ∀ i ∈ R, 0 < N i ∨ ∃ k, (z k).1 = i

private theorem row_head (R : Finset (Fin q)) (N : Fin q → ℕ) (a : Cell q)
    (z : Fin d → Cell q) :
    rowEvent R N (Fin.cons a z) ↔ rowEvent R (addLetter N a.1) z := by
  simp only [rowEvent,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  by_cases h : a.1 = i
  · subst i
    simp [addLetter_self]
  · simp [h,addLetter_ne N h]

theorem chance_rows (t : Cell q → ℝ) (R : Finset (Fin q)) (d : ℕ) (N : Fin q → ℕ) :
    chance (d:=d) (rowEvent R N) t =
      Penalty87.expect (lineRow t) d (fun c => if ∀ i ∈ R, 0 < c i then (1:ℝ) else 0) N := by
  induction d generalizing N with
  | zero => simp [chance,wordWeight,rowEvent,Penalty87.expect]
  | succ d ih =>
    rw [chance_cons,Penalty87.expect,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    unfold lineRow
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    have he : (fun z : Fin d → Cell q => rowEvent R N (Fin.cons (i,j) z)) =
        rowEvent R (addLetter N i) := funext fun z => propext (row_head R N (i,j) z)
    rw [he]
    exact ih _

theorem lineRow_law {t : Cell q → ℝ} (ht : Law t) : Law (lineRow t) := by
  refine ⟨fun _ => sum_nonneg (fun _ _ => ht.nn _),?_⟩
  have h := ht.total
  rw [Fintype.sum_prod_type] at h
  exact h

/-- The mass outside the required rows represents the probability of a blank. -/
theorem row_coverage_bound {t : Cell q → ℝ} (ht : Law t) (R : Finset (Fin q))
    (hR : R.Nonempty) (d : ℕ) :
    chance (d:=d) (rowEvent R 0) t ≤ Draw84.P d R.card (∑ i ∈ R,lineRow t i) := by
  have : Nonempty (↥R) := hR.to_subtype
  have hm := lineRow_law ht
  have hs : ∑ i ∈ R, lineRow t i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => hm.nn _)).trans_eq hm.total
  have h := Draw84.equal_best (fun i : ↥R => lineRow t i.val) (fun i => hm.nn _)
    (sum_coe_sort R (lineRow t)) hs d
  rw [chance_rows]
  rw [Fintype.card_coe] at h
  refine le_trans (le_of_eq ?_) ((coverage_mixed _ hm.total R d).trans_le h)
  congr 1
  funext c
  split <;> simp_all

end PaperB.Overlap107
#print axioms PaperB.Overlap107.chance_cons
#print axioms PaperB.Overlap107.chance_rows
#print axioms PaperB.Overlap107.lineRow_law
#print axioms PaperB.Overlap107.row_coverage_bound
