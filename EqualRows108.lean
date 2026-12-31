module
public import Equal108
public import Thinning84
public import Concave84

@[expose] public section

/-! Removing required rows for the two-column bound. A required row can
be charged at min(1,d pᵢ), retaining the coverage requirement for all
other rows. This avoids choosing or permuting two witness positions. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1200000
variable {q d : ℕ} {t : Cell q → ℝ} {R : Finset (Fin q)}

def rowHit (t : Cell q → ℝ) (d : ℕ) (R : Finset (Fin q)) :=
  chance (d:=d) (rowEvent R 0) t

theorem rowHit_nonneg (ht : Law t) (d : ℕ) (R : Finset (Fin q)) :
    0 ≤ rowHit t d R := by
  refine sum_nonneg fun z _ => ?_
  unfold wordWeight
  split
  · exact prod_nonneg fun _ _ => ht.nn _
  · exact le_rfl

theorem rowHit_weaken (ht : Law t) (d : ℕ) {R S : Finset (Fin q)} (h : S ⊆ R) :
    rowHit t d R ≤ rowHit t d S :=
  chance_mono ht fun _ hx i hi => hx i (h hi)

theorem rowHit_uniform (ht : Law t) (d : ℕ) (hR : R.Nonempty) :
    rowHit t d R ≤ Draw84.p d R.card := by
  have hm := lineRow_law ht
  let z := ∑ i ∈ R, lineRow t i
  have hz : z ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => hm.nn _)).trans_eq hm.total
  have hp : 0 ≤ z := sum_nonneg fun i _ => hm.nn _
  have hk : 0 < R.card := card_pos.mpr hR
  have h := Draw84.thin_bound (1-z) 0 (sub_nonneg.mpr hz) (by linarith only [hp])
    zero_le_one (fun i => Draw84.p i R.card) d (fun i _ => by simpa using Draw84.p_mono hk i)
    d 0 (by omega)
  simp only [Draw84.p,Draw84.thin_cover,sub_sub_cancel,mul_one_div,mul_zero,sub_zero,
    one_pow,one_mul,add_zero] at h
  exact (row_coverage_bound ht R hR d).trans h

private theorem row_cons_event (R : Finset (Fin q)) (a : Cell q) (z : Fin d → Cell q) :
    rowEvent R 0 (Fin.cons a z) ↔ rowEvent (R.erase a.1) 0 z := by
  simp only [rowEvent,Pi.zero_apply,lt_self_iff_false,false_or,Fin.exists_fin_succ,
    Fin.cons_zero,Fin.cons_succ,mem_erase]
  constructor
  · intro h i hi
    exact (h i hi.2).resolve_left (Ne.symm hi.1)
  · intro h i hi
    by_cases e : a.1 = i
    · exact Or.inl e
    exact Or.inr (h i ⟨Ne.symm e,hi⟩)

theorem rowHit_succ (t : Cell q → ℝ) (d : ℕ) (R : Finset (Fin q)) :
    rowHit t (d+1) R = ∑ i, lineRow t i * rowHit t d (R.erase i) := by
  rw [rowHit,chance_cons,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  unfold lineRow
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have he : (fun z : Fin d → Cell q => rowEvent R 0 (Fin.cons (i,j) z)) =
      rowEvent (R.erase i) 0 := funext fun z => propext (row_cons_event R (i,j) z)
  rw [he]
  rfl

theorem rowHit_step (ht : Law t) (d : ℕ) (R : Finset (Fin q)) :
    rowHit t d R ≤ rowHit t (d+1) R := by
  rw [rowHit_succ]
  have hm := lineRow_law ht
  calc
    _ = ∑ i, lineRow t i * rowHit t d R := by rw [←sum_mul,hm.total,one_mul]
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (rowHit_weaken ht d (erase_subset i R)) (hm.nn i)

theorem rowHit_mark (ht : Law t) (d : ℕ) (i : Fin q) (hi : i ∉ R) :
    rowHit t d (insert i R) ≤ (d:ℝ)*lineRow t i*rowHit t d R := by
  have hm := lineRow_law ht
  induction d generalizing R with
  | zero =>
    have h (z : Fin 0 → Cell q) : ¬ rowEvent (insert i R) 0 z := by
      intro he
      have hh := he i (mem_insert_self _ _)
      simp at hh
    simp [rowHit,chance,wordWeight,h]
  | succ d ih =>
    have h (j : Fin q) :
        lineRow t j * rowHit t d ((insert i R).erase j) ≤
        (if i = j then lineRow t i * rowHit t d R else 0) +
          ((d:ℝ)*lineRow t i)*(lineRow t j * rowHit t d (R.erase j)) := by
      by_cases e : i = j
      · subst j
        rw [ite_eq_left rfl,erase_insert hi]
        exact le_add_of_nonneg_right (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hm.nn _))
          (mul_nonneg (hm.nn _) (rowHit_nonneg ht _ _)))
      rw [ite_eq_right e,zero_add,erase_insert_of_ne e]
      have he := ih (R:=R.erase j) (fun h => hi (mem_erase.mp h).2)
      linarith only [mul_le_mul_of_nonneg_left he (hm.nn j)]
    have hh := sum_le_sum (s:=univ) fun j _ => h j
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i),←mul_sum,←rowHit_succ,
      ←rowHit_succ] at hh
    push_cast
    linarith only [hh,mul_le_mul_of_nonneg_left (rowHit_step ht d R) (hm.nn i)]

theorem rowHit_min (ht : Law t) (d : ℕ) (i : Fin q) (hi : i ∉ R) :
    rowHit t d (insert i R) ≤ min 1 ((d:ℝ)*lineRow t i)*rowHit t d R := by
  rcases le_total 1 ((d:ℝ)*lineRow t i) with h|h
  · rw [min_eq_left h,one_mul]
    exact rowHit_weaken ht d (subset_insert _ _)
  rw [min_eq_right h]
  exact rowHit_mark ht d i hi

theorem rowHit_two (ht : Law t) (d : ℕ) (hR : R.Nonempty) {i j : Fin q}
    (hne : i ≠ j) (hi : i ∉ R) (hj : j ∉ R) :
    rowHit t d (insert i (insert j R)) ≤
    min 1 ((d:ℝ)*lineRow t i)*min 1 ((d:ℝ)*lineRow t j)*Draw84.p d R.card := by
  have hp (k : Fin q) : 0 ≤ min 1 ((d:ℝ)*lineRow t k) :=
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) ((lineRow_law ht).nn k))
  rw [mul_assoc]
  refine (rowHit_min ht d i (show i ∉ insert j R by simp [hne,hi])).trans
    (mul_le_mul_of_nonneg_left ?_ (hp _))
  exact (rowHit_min ht d j hj).trans
    (mul_le_mul_of_nonneg_left (rowHit_uniform ht d hR) (hp _))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rowHit_uniform
#print axioms PaperB.Overlap107.rowHit_succ
#print axioms PaperB.Overlap107.rowHit_step
#print axioms PaperB.Overlap107.rowHit_mark
#print axioms PaperB.Overlap107.rowHit_min
#print axioms PaperB.Overlap107.rowHit_two
