module
public import Both111

@[expose] public section

/-! Condition a single draw on excluding a prescribed row and column.
The removed mass counts the intersection just once. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {a b : Cell q} {t : Cell q → ℝ}

def bothMass111 (t : Cell q → ℝ) (b : Cell q) :=
  1-lineRow t b.1-lineCol t b.2+t b

def bothLaw111 (t : Cell q → ℝ) (b c : Cell q) :=
  if compat b c then t c / bothMass111 t b else 0

theorem both_mass111 (ht : Law t) (b : Cell q) :
    (∑ c, if compat b c then t c else 0) = 1-lineRow t b.1-lineCol t b.2+t b := by
  let x := fun i j => t (i,j)
  have h : ∑ i, ∑ j, x i j = 1 := by
    have h' := ht.total
    rw [Fintype.sum_prod_type] at h'
    exact h'
  change (∑ c, if compat b c then cell x c else 0) = _
  rw [compat_sum]
  unfold avail
  simp_rw [sum_erase_eq_sub (mem_univ _)]
  rw [sum_sub_distrib,h]
  unfold lineRow lineCol
  dsimp [x]
  ring

theorem both_mass_bounds111 (ht : Law t) (b : Cell q) :
    0 ≤ bothMass111 t b ∧ bothMass111 t b ≤ 1 := by
  rw [bothMass111,←both_mass111 ht]
  constructor
  · exact sum_nonneg fun i _ => ite_nonneg (ht.nn i) le_rfl
  refine (sum_le_sum (s:=univ) (g:=t) ?_).trans_eq ht.total
  intro i _
  split
  · exact le_rfl
  exact ht.nn _

theorem both_law111 (ht : Law t) (hz : 0 < bothMass111 t b) : Law (bothLaw111 t b) := by
  constructor
  · intro c
    exact ite_nonneg (div_nonneg (ht.nn c) hz.le) le_rfl
  have he (c : Cell q) : bothLaw111 t b c =
      (if compat b c then t c else 0) / bothMass111 t b := by
    unfold bothLaw111
    split <;> simp
  simp_rw [he]
  rw [←sum_div,both_mass111 ht]
  exact div_self hz.ne'

theorem both_chance111 (E : (Fin d → Cell q) → Prop) (hz : 0 < bothMass111 t b) :
    chance (fun z => E z ∧ ∀ i, compat b (z i)) t =
      (bothMass111 t b)^d * chance E (bothLaw111 t b) := by
  unfold chance
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : E z
  · by_cases h : ∀ i, compat b (z i)
    · have hs (i : Fin d) : bothLaw111 t b (z i) = t (z i)/bothMass111 t b :=
        ite_eq_left (h i)
      simp only [wordWeight,ite_eq_left he,ite_eq_left (And.intro he h),hs,prod_div_distrib,
        prod_const,card_univ,Fintype.card_fin,mul_div_cancel₀ _ (pow_ne_zero _ hz.ne')]
    · have hzero : ∏ i, bothLaw111 t b (z i) = 0 := by
        push Not at h
        obtain ⟨i,hi⟩ := h
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
      simp [wordWeight,h,hzero]
  · simp [wordWeight,he]

theorem both_cond111 (a : Cell q) (hz : 0 < bothMass111 t b) :
    chance (d:=d) (both111 a b) t =
      (1-lineRow t b.1-lineCol t b.2+t b)^d *
        chance (d:=d) (fun z => valid a (Fin.cons b z)) (bothLaw111 t b) :=
  both_chance111 (fun z => valid a (Fin.cons b z)) hz

end PaperB.Overlap107
#print axioms PaperB.Overlap107.both_mass111
#print axioms PaperB.Overlap107.both_mass_bounds111
#print axioms PaperB.Overlap107.both_law111
#print axioms PaperB.Overlap107.both_chance111
#print axioms PaperB.Overlap107.both_cond111
