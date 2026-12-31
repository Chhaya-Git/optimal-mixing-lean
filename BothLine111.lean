module
public import BothCond111

@[expose] public section

/-! Exact marginals of the law after row and column deletion. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {a b : Cell q} {t : Cell q → ℝ}

theorem both_row111 (t : Cell q → ℝ) (b : Cell q) (i : Fin q) :
    lineRow (bothLaw111 t b) i =
     if i = b.1 then 0 else (lineRow t i-t (i,b.2))/bothMass111 t b := by
  by_cases h : i = b.1
  · simp [lineRow,bothLaw111,compat,h]
  have hz : bothLaw111 t b (i,b.2) = 0 := by simp [bothLaw111,compat]
  have hrow : lineRow t i-t (i,b.2) = ∑ j ∈ univ.erase b.2, t (i,j) := by
    rw [sum_erase_eq_sub (mem_univ _)]
    rfl
  rw [ite_eq_right h,hrow,sum_div,lineRow,←sum_erase_add _ _ (mem_univ b.2),hz,add_zero]
  exact sum_congr rfl fun _ hj => ite_eq_left ⟨h,(mem_erase.mp hj).1⟩

theorem both_col111 (t : Cell q → ℝ) (b : Cell q) (j : Fin q) :
    lineCol (bothLaw111 t b) j =
     if j = b.2 then 0 else (lineCol t j-t (b.1,j))/bothMass111 t b := by
  by_cases h : j = b.2
  · simp [lineCol,bothLaw111,compat,h]
  have hz : bothLaw111 t b (b.1,j) = 0 := by simp [bothLaw111,compat]
  have hcol : lineCol t j-t (b.1,j) = ∑ i ∈ univ.erase b.1, t (i,j) := by
    rw [sum_erase_eq_sub (mem_univ _)]
    rfl
  rw [ite_eq_right h,hcol,sum_div,lineCol,←sum_erase_add _ _ (mem_univ b.1),hz,add_zero]
  exact sum_congr rfl fun _ hi => ite_eq_left ⟨(mem_erase.mp hi).1,h⟩

/-- The same scalar identity holds at zero surviving mass. The divided
weights then vanish and are not a probability law. -/
theorem both_cond_all111 (ht : Law t) (a b : Cell q) (d : ℕ) :
    chance (d:=d) (both111 a b) t =
      (bothMass111 t b)^d * chance (d:=d) (fun z => valid a (Fin.cons b z)) (bothLaw111 t b) := by
  rcases (both_mass_bounds111 ht b).1.eq_or_lt with h|h
  · cases d with
    | zero =>
      have he (z : Fin 0 → Cell q) : both111 a b z ↔ valid a (Fin.cons b z) := by
        simp [both111]
      simp [chance,wordWeight,he]
    | succ d =>
      rw [←h,zero_pow (by omega : d+1 ≠ 0),zero_mul]
      unfold chance
      refine sum_eq_zero fun z _ => ?_
      unfold wordWeight
      split
      · rename_i hz
        have he : t (z 0) ≤ bothMass111 t b := by
          rw [bothMass111,←both_mass111 ht]
          exact le_trans (le_of_eq (ite_eq_left (hz.2 0 : compat b (z 0))).symm)
            (single_le_sum (f:=fun c => if compat b c then t c else 0)
              (fun c _ => ite_nonneg (ht.nn c) le_rfl) (mem_univ _))
        exact prod_eq_zero (mem_univ 0) (le_antisymm (he.trans_eq h.symm) (ht.nn _))
      exact rfl
  exact both_cond111 a h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.both_row111
#print axioms PaperB.Overlap107.both_col111
#print axioms PaperB.Overlap107.both_cond_all111
