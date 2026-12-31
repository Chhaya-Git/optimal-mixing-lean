module
public import Mix111
public import PermProfile108

@[expose] public section

/-! Symmetry of the marked word at independence. Relabelling only the
columns suffices because the perturbation has zero sum in each row. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t : Cell q → ℝ}

/-- Coefficient multiplying the perturbation at a letter in position i. -/
def letter111 (a : Cell q) (t : Cell q → ℝ) (i : Fin d) (b : Cell q) :=
  ∑ z : Fin d → Cell q, if valid a z ∧ z i = b then
    ∏ k ∈ univ.erase i, product111 t (z k) else 0

theorem expand_marked111 (a : Cell q) (t : Cell q → ℝ) :
    marked111 (d:=d) (valid a) t 0 =
      ∑ i : Fin d, ∑ b, change111 t b * letter111 a t i b := by
  unfold marked111 letter111
  simp_rw [mix111_zero,mul_sum]
  calc
    _ = ∑ z : Fin d → Cell q, ∑ i : Fin d, ∑ b, change111 t b *
        (if valid a z ∧ z i = b then ∏ k ∈ univ.erase i, product111 t (z k) else 0) := by
      refine sum_congr rfl fun z _ => ?_
      by_cases h : valid a z
      · simp [h,mul_ite]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm

theorem letter_column111 (a : Cell q) {c : ℝ}
    (hv : ∀ j ≠ a.2, lineCol t j = c)
    (i : Fin d) (j k l : Fin q) (hk : k ≠ a.2) (hl : l ≠ a.2) :
    letter111 a t i (j,k) = letter111 a t i (j,l) := by
  let σ := Equiv.swap k l
  have hs : σ a.2 = a.2 := Equiv.swap_apply_of_ne_of_ne hk.symm hl.symm
  have he : permCell σ a = a := Prod.ext rfl hs
  have hb : permCell σ (j,k) = (j,l) := Prod.ext rfl (Equiv.swap_apply_left _ _)
  refine Fintype.sum_equiv (permWord d σ) _ _ fun z => ?_
  have hf := valid_permute σ a z
  rw [he] at hf
  have hm : permWord d σ z i = (j,l) ↔ z i = (j,k) := by
    rw [←hb]
    exact (permCell σ).injective.eq_iff
  by_cases h : valid a z ∧ z i = (j,k)
  · rw [ite_eq_left h,ite_eq_left (And.intro (hf.mpr h.1) (hm.mpr h.2))]
    refine prod_congr rfl fun n _ => ?_
    have hx := (h.1.1 n).2
    have hy := ((hf.mpr h.1).1 n).2
    rw [product111,product111,hv _ hx,hv _ hy]
    rfl
  exact (ite_eq_right h).trans (ite_eq_right
    (fun h' => h ⟨hf.mp h'.1,hm.mp h'.2⟩)).symm

theorem change_row111 (ht : Law t) (j : Fin q) : ∑ k, change111 t (j,k) = 0 := by
  have he : ∑ k, lineCol t k = 1 := by
    unfold lineCol
    rw [sum_comm]
    exact (lineRow_law ht).total
  simp only [change111,product111,sum_sub_distrib,←mul_sum,he,mul_one]
  exact sub_self _

theorem column_slope111 (ht : Law t) (a : Cell q)
    (ha : ∀ b, 0 < t b → b.2 ≠ a.2) {c : ℝ}
    (hv : ∀ j ≠ a.2, lineCol t j = c) :
    marked111 (d:=d) (valid a) t 0 = 0 := by
  obtain ⟨b,hb⟩ := ht.some_pos
  have hx (j : Fin q) : t (j,a.2) = 0 :=
    (ht.nn _).eq_or_lt.elim Eq.symm fun h => ((ha _ h) rfl).elim
  have hz (j : Fin q) : change111 t (j,a.2) = 0 := by
    simp [change111,product111,lineCol,hx]
  rw [expand_marked111]
  refine sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun j _ => ?_
  calc
    _ = ∑ k, change111 t (j,k) * letter111 a t i (j,b.2) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k = a.2
      · rw [hk,hz,zero_mul,zero_mul]
      rw [letter_column111 a hv i j k b.2 hk (ha b hb)]
    _ = 0 := by rw [←sum_mul,change_row111 ht,zero_mul]

theorem independent_slope111 (ht : Law t) (a : Cell q)
    (ha : ∀ b, 0 < t b → compat a b)
    (hu : ∀ i ≠ a.1, lineRow t i = 1/((q:ℝ)-1))
    (hv : ∀ j ≠ a.2, lineCol t j = 1/((q:ℝ)-1)) :
    marked111 (d:=d) (valid a) t 0 = 0 := by
  -- Column symmetry alone suffices. Retain the symmetric interface.
  have _ := hu
  exact column_slope111 ht a (fun b hb => (ha b hb).2) hv

end PaperB.Overlap107
#print axioms PaperB.Overlap107.expand_marked111
#print axioms PaperB.Overlap107.letter_column111
#print axioms PaperB.Overlap107.change_row111
#print axioms PaperB.Overlap107.column_slope111
#print axioms PaperB.Overlap107.independent_slope111
