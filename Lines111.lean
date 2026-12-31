module
public import Require111
public import FactorCov111

@[expose] public section

/-! One- and two-letter differences on one axis. The sign is negative
exactly for a repeated label. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {t : Cell q → ℝ}

def flag111 (P : Prop) : ℝ := if P then 1 else 0

theorem flag_and111 (P Q : Prop) :
    flag111 (P ∧ Q) = flag111 P * flag111 Q := by
  by_cases hp : P <;> simp [flag111,hp]

theorem needs_lack111 (I : Finset (Fin q)) (w : Fin d → Fin q) :
    needs111 I w ↔ lack111 I w = ∅ := by
  simp [needs111,lack111,Finset.eq_empty_iff_forall_notMem]

theorem lack_cons111 (I : Finset (Fin q)) (z : Fin d → Cell q) (b : Cell q)
    (f : Cell q → Fin q) :
    lack111 I (fun i => f ((Fin.cons b z : Fin (d+1) → Cell q) i)) = (lack111 I (fun i => f (z i))).erase (f b) := by
  ext i
  simp only [lack111,mem_filter,mem_erase,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]
  rw [show f b ≠ i ↔ i ≠ f b from ne_comm]
  tauto

theorem diff_one111 (S : Finset (Fin q)) (i : Fin q) :
    flag111 (S.erase i = ∅) - flag111 (S = ∅) = flag111 (S = {i}) := by
  by_cases hi : i ∈ S
  · have hs : S ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,hi⟩
    have h : S.erase i = ∅ ↔ S = {i} := by
      refine ⟨fun he => ?_,by rintro rfl; simp⟩
      rw [← insert_erase hi,he]
      rfl
    simp [flag111,hs,h]
  have hs : S ≠ {i} := by rintro rfl; simp at hi
  rw [erase_eq_of_notMem hi,sub_self,flag111,ite_eq_right hs]

def sameSign111 (i k : Fin q) : ℝ := if i = k then -1 else 1

theorem diff_two111 (S : Finset (Fin q)) (i k : Fin q) :
    flag111 (S.erase k = {i}) - flag111 (S = {i}) =
      sameSign111 i k * flag111 (S = {i,k}) := by
  by_cases hi : i = k
  · subst k
    have he : S.erase i ≠ {i} := by
      intro h
      exact notMem_erase i S (by rw [h]; simp)
    by_cases h : S = {i} <;> simp [flag111,sameSign111,he,h]
  by_cases hk : k ∈ S
  · have hs : S ≠ {i} := by rintro rfl; simp [Ne.symm hi] at hk
    have he : S.erase k = {i} ↔ S = {i,k} := by
      refine ⟨fun h => ?_,by rintro rfl; rw [pair_comm,erase_insert (by simp [Ne.symm hi])]⟩
      rw [←insert_erase hk,h,pair_comm]
    simp [flag111,sameSign111,hs,hi,he]
  have he : S ≠ {i,k} := by rintro rfl; simp at hk
  rw [erase_eq_of_notMem hk,sub_self,flag111,ite_eq_right he,mul_zero]

theorem subtract_axes111 (ht : Law t) (f g : Fin q → ℝ) (v w : ℝ) :
    (∑ b, change111 t b * (f b.1 * g b.2)) =
      ∑ b, change111 t b * ((f b.1 - v) * (g b.2 - w)) := by
  rw [change_cov111,cov_translate111 ht f g v w,←change_cov111]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.lack_cons111
#print axioms PaperB.Overlap107.diff_one111
#print axioms PaperB.Overlap107.diff_two111
#print axioms PaperB.Overlap107.subtract_axes111
