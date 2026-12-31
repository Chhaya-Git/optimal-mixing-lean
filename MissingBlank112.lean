module
public import Missing112
public import FactorSubset111

@[expose] public section

/-! The experiment avoids i and covers A. Any label outside A other than
i is a blank. A change in the mass of this blank can be charged to each
of the possible positions of the first additional blank. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q d : ℕ} {I A : Finset (Fin q)} {p : Fin q → ℝ} {i j : Fin q}

def avoid112 (p : Fin q → ℝ) (d : ℕ) (A : Finset (Fin q)) (i : Fin q) :=
  chance (d:=d) (fun w => needs111 A w ∧ ∀ k, w k ≠ i) p

theorem avoid_nonneg112 (hp : Law p) (d : ℕ) (A : Finset (Fin q)) (i : Fin q) :
    0 ≤ avoid112 p d A i := by
  refine sum_nonneg fun w _ => ?_
  unfold wordWeight
  split
  · exact prod_nonneg fun _ _ => hp.nn _
  exact le_rfl

theorem avoid_eq112 (p : Fin q → ℝ) (d : ℕ) (A : Finset (Fin q)) (i : Fin q) :
    avoid112 p d A i =
      chance (d:=d) (needs111 A) p - chance (d:=d) (needs111 (insert i A)) p := by
  unfold avoid112 chance
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  have he : needs111 (insert i A) w ↔ (∃ k, w k = i) ∧ needs111 A w := by
    simp [needs111]
  by_cases hi : ∃ k, w k = i
  · have hh : ¬ ∀ k, w k ≠ i := by simpa using hi
    simp [wordWeight,hh,he,hi]
  have hh : ∀ k, w k ≠ i := by simpa using hi
  simp [wordWeight,hh,he]

theorem singleton_eq112 (p : Fin q → ℝ) (d : ℕ) (hi : i ∈ I) :
    singletonLine111 d I p i = avoid112 p d (I.erase i) i := by
  unfold singletonLine111 avoid112
  refine congrArg (fun E => chance (d:=d) E p) (funext fun w => propext ?_)
  simp only [lack_target111 (singleton_subset_iff.mpr hi),sdiff_singleton_eq_erase,
    mem_singleton]

theorem avoid_step112 (p : Fin q → ℝ) (d : ℕ) (A : Finset (Fin q)) (i : Fin q) :
    avoid112 p (d+1) A i = ∑ k ∈ univ.erase i, p k * avoid112 p d (A.erase k) i := by
  rw [avoid112,chance_cons]
  rw [←sum_erase_add _ _ (mem_univ i)]
  have he : chance (d:=d) (fun w => needs111 A (Fin.cons i w) ∧
      ∀ k, (Fin.cons i w : Fin (d+1) → Fin q) k ≠ i) p = 0 := by
    simp [chance,wordWeight,Fin.forall_fin_succ]
  rw [he,mul_zero,add_zero]
  refine sum_congr rfl fun k hk => ?_
  have hki := (mem_erase.mp hk).1
  congr 1
  refine congrArg (fun E => chance (d:=d) E p) (funext fun w => propext ?_)
  have hn : needs111 A (Fin.cons k w) ↔ needs111 (A.erase k) w := by
    simp only [needs111,Fin.exists_fin_succ,Fin.cons_zero,Fin.cons_succ,mem_erase]
    constructor
    · exact fun h u hu => (h u hu.2).resolve_left (Ne.symm hu.1)
    intro h u hu
    by_cases he : k = u
    · exact Or.inl he
    exact Or.inr (h u ⟨Ne.symm he,hu⟩)
  simp only [hn,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hki,h.2⟩⟩

theorem avoid_blank112 (p : Fin q → ℝ) (d : ℕ) (A : Finset (Fin q))
    (hj : j ∉ A) (hji : j ≠ i) :
    avoid112 p (d+1) A i =
      (∑ k ∈ (univ.erase i).erase j, p k * avoid112 p d (A.erase k) i) +
      p j * avoid112 p d A i := by
  rw [avoid_step112,←sum_erase_add _ _ (mem_erase.mpr ⟨hji,mem_univ _⟩),erase_eq_of_notMem hj]

theorem avoid_grow112 (hp : Law p) (d : ℕ) (A : Finset (Fin q)) (i : Fin q) :
    (1-p i)*avoid112 p d A i ≤ avoid112 p (d+1) A i := by
  have he : (∑ k ∈ univ.erase i, p k) = 1-p i := by rw [sum_erase_eq_sub (mem_univ _),hp.total]
  rw [avoid_step112,←he,sum_mul]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp.nn k)
  exact chance_mono hp fun w hw => ⟨fun a ha => hw.1 a (mem_erase.mp ha).2,hw.2⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.avoid_nonneg112
#print axioms PaperB.Overlap107.avoid_eq112
#print axioms PaperB.Overlap107.singleton_eq112
#print axioms PaperB.Overlap107.avoid_step112
#print axioms PaperB.Overlap107.avoid_blank112
#print axioms PaperB.Overlap107.avoid_grow112
